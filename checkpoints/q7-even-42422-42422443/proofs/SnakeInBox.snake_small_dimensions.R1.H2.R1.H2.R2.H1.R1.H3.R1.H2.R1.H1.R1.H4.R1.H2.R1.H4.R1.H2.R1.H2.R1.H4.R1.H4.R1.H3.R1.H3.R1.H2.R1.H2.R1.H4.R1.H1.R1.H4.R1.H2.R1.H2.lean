import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s29761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035914782559158279) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 1035923578652639278) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107553867) (lf 1022438074309378108) (lf 6107553867) (lf 6107553867)) (node (lf 15638077617) (lf 999920074696130598) (lf 15638077617) (lf 15638077617))) (node (node (lf 13624369291) (lf 1035926879268028468) (lf 13624369291) (lf 13624369291)) (node (lf 26941189316623) (lf 8412697194487219961932) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1153024868095590412) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884832075838) (lf 7674737355146901635140) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10182836929063844724740) (lf 1135026961925505114) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 1022425976594284558) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353229) (lf 999902481301864468) (lf 16980353229) (lf 16980353229)) (lf 3440941)) (node (node (lf 990895282450497676) (lf 1134993975838162974) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 69823216607263) (lf 124809469231136) (lf 69823216607263) (lf 69823216607263)) (node (lf 909411) (lf 6789194540624220913696) (lf 909411) (lf 909411)) (lf 3375461))) (node (node (node (lf 1204359) (lf 112155286667271) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8043699249423435006004) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1022438074846249028) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 999920075367219248) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044522893318) (lf 1026922978548154426) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015105872015) (lf 1035947767908483158) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 7305604285601620901902) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 140752388227152) (lf 3514795) (lf 3514795))) (node (node (lf 2214797333) (lf 1144040758250029158) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1022420479438716948) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 1153009475603660822) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 88521357615255) (lf 927840484519739436) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325409) (lf 1044959919126413348) (lf 4228325409) (lf 4228325409)) (node (lf 1958059) (lf 8117423164328507850784) (lf 1958059) (lf 1958059)) (lf 3506539))) (node (node (node (lf 1613957) (lf 139646432804871) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 7600977394952135344186) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 1044959922079203408) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 999920075904090168) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473615) (lf 1026932874287022156) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 9372081023002843512934) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419007622332438) (lf 999900281875922958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211535)) (node (node (lf 14698111115) (lf 6862972508620426952734) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276715) (lf 1022421579084578838) (lf 105015911276715) (lf 105015911276715)) (node (lf 1062975421309026468) (lf 1153029266813255702) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439)) (node (node (lf 105014031999119) (lf 981897974504865836) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 140754334040102) (lf 14161600707) (lf 14161600707)) (node (lf 1941709) (lf 6936768495413189017636) (lf 1941709) (lf 1941709)) (lf 3473789))) (node (node (node (lf 1187975) (lf 1035923580867362862) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 9298140900131284402234) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 1153002877862707212) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329366109) (lf 1153035866433257532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14027071633) (lf 1144027563976278094) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 1022438071088152588) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 1153042460416114702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162395)) (node (node (lf 14832328845) (lf 8486340030305348829214) (lf 14832328845) (lf 14832328845)) (node (lf 8389107757) (lf 1022438072027676698) (lf 8389107757) (lf 8389107757)) (node (lf 57731273498665) (lf 999890387076431898) (lf 57731273498665) (lf 57731273498665)) (lf 3424599)) (node (node (lf 10805821584) (lf 9371756733043346669614) (lf 10805821584) (lf 10805821584)) (node (lf 98530627489893313900199942) (lf 1022424879901212728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 1153035864822644772) (lf 16040911023) (lf 16040911023)) (lf 783713205641134110)))) (node (node (node (node (lf 286727) (lf 1134993976576671774) (lf 286727) (lf 286727)) (node (lf 1026919682161262724) (lf 9371927869829187059758) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980291) (lf 1044959920737026108) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469257216176) (lf 7010591507102250238000) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887797105876965343236) (lf 1144013270325116980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 9298185946023162839116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 999913475881435148) (lf 5436448841) (lf 5436448841)) (node (lf 1153061709118554334) (lf 1153035866970128452) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1220755) (lf 1035953267547095140) (lf 1220755) (lf 1220755)) (node (lf 12819308711) (lf 1044959917650018318) (lf 12819308711) (lf 12819308711)) (node (lf 140202699514015) (lf 999913476418306068) (lf 140202699514015) (lf 140202699514015)) (lf 3408175)) (node (node (lf 18144022454287) (lf 9298140884738121613342) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911243935) (lf 140754333990944) (lf 105015911243935) (lf 105015911243935)) (node (lf 811051) (lf 1153018272367902752) (lf 811051) (lf 811051)) (lf 3506533))) (node (node (node (lf 1335435) (lf 9060401196) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 8486430114392524308532) (lf 2751782949) (lf 2751782949)) (node (lf 59929625501773) (lf 140752723673156) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056419) (lf 7010609525898806263864) (lf 2056419) (lf 2056419))) (node (node (lf 113811198713999) (lf 1135009369605242938) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 1144039658134208598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728709) (lf 7305631307199385174030) (lf 1728709) (lf 1728709)) (node (lf 3211529) (lf 1153049062720471132) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1144052852877934716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515689) (lf 1022438071625023508) (lf 1515689) (lf 1515689)) (node (lf 1859747) (lf 999895884366217238) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 88521357582479) (lf 1144013269854748716) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094042145) (lf 1022418281623388198) (lf 4094042145) (lf 4094042145)) (node (lf 2056363) (lf 8117459193125526880288) (lf 2056363) (lf 2056363)) (lf 3359091))) (node (node (node (lf 319495) (lf 837765197128482862) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 8486421110491804434490) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 1044959922884509788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908921) (lf 7674701321951836094524) (lf 1908921) (lf 1908921))) (node (node (lf 5435957261) (lf 1135019265209892940) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 1022401787203895308) (lf 3959840803) (lf 3959840803)) (node (lf 12765696388745191374874) (lf 1153024868229808142) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326223)) (node (node (lf 120409073901723) (lf 9297942726354516951070) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 1022438071759241238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 999913476552523798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437)) (node (node (lf 7010483411371519295630) (lf 126450683002924) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953832472922519257092) (lf 1022424879364341808) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523735143) (lf 8117396144929766834212) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 1384593) (lf 1144009971319816199) (lf 1384593) (lf 1384593)) (node (lf 26941055131661) (lf 9371972912422530613306) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439695047) (lf 7231862344203410636812) (lf 122609439695047) (lf 122609439695047)) (node (lf 14020088513050138345532) (lf 1044957171957956668) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1812111379) (lf 125353386082390) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 140752723214348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869901) (lf 6936651393026784149524) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 14832378005) (lf 918821191174160414) (lf 14832378005) (lf 14832378005)) (node (lf 16980091061) (lf 140752723329050) (lf 16980091061) (lf 16980091061)) (node (lf 15638257893) (lf 1153024869035114522) (lf 15638257893) (lf 15638257893)) (lf 3391835)) (node (node (lf 12013838499) (lf 8043618181331607306286) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 124809469427768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927441) (lf 999895885439959078) (lf 16040927441) (lf 16040927441)) (lf 837756396002066439)))) (node (node (node (node (lf 548875) (lf 1144001175831429150) (lf 548875) (lf 548875)) (node (lf 10846892702916925472774) (lf 7527109350565335220276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698537163) (lf 1022424880303865918) (lf 14698537163) (lf 14698537163)) (node (lf 974965) (lf 8117414165925346115632) (lf 974965) (lf 974965))) (node (node (lf 13758505101) (lf 918836587625283642) (lf 13758505101) (lf 13758505101)) (node (lf 97318524510351) (lf 9372081008709192351820) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 140752387670028) (lf 14027448465) (lf 14027448465)) (node (lf 17249067261) (lf 1153035867104346182) (lf 17249067261) (lf 17249067261))) (node (node (lf 10256524826167014998022) (lf 1144039658134208517) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259543) (lf 1022399588717477908) (lf 12819259543) (lf 12819259543)) (node (lf 1144036915530023070) (lf 7305604289999667413014) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326257)) (node (node (lf 34636831121423) (lf 9298194927933650157598) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325167) (lf 1022420480512458788) (lf 17114325167) (lf 17114325167)) (node (lf 1958125) (lf 999900283083882528) (lf 1958125) (lf 1958125)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 125351036813319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 8412697181293080428596) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 124809469542470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859763) (lf 1153024871048380472) (lf 1859763) (lf 1859763))) (node (node (lf 6420178585566483398790) (lf 1144016568389681159) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 8486529214475047567450) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1613973) (lf 1153009475066789902) (lf 1613973) (lf 1613973)) (lf 3326217)) (node (node (lf 10404368998033136959498) (lf 918821190502809630) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 33539064487979) (lf 1130531059751780372) (lf 33539064487979) (lf 33539064487979)) (node (lf 107598678076773038304280644) (lf 7010609507207108591638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522881)) (node (node (lf 122606352326799) (lf 1035930175722176556) (lf 122606352326799) (lf 122606352326799)) (node (lf 1441185969646010400) (lf 1022424878693253158) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8389501029) (lf 999913477223612448) (lf 8389501029) (lf 8389501029)) (lf 3252619))) (node (node (node (lf 1368199) (lf 927837189810274350) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 8486430117691059191866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898083468) (lf 17181687907) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040507) (lf 1153025970828460092) (lf 1040507) (lf 1040507))) (node (node (lf 9731956877) (lf 1144026464598868044) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1022413881831981068) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350227) (lf 999906878945787918) (lf 122610379350227) (lf 122610379350227)) (lf 3277077)) (node (node (lf 10805797013) (lf 8412526032412612132894) (lf 10805797013) (lf 10805797013)) (node (lf 4094124085) (lf 140752723296278) (lf 4094124085) (lf 4094124085)) (node (lf 128108608413863) (lf 1044957169407819798) (lf 128108608413863) (lf 128108608413863)) (lf 3457359)) (node (node (lf 8191210140627843072142) (lf 1135026961187029036) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758931139) (lf 124809469362224) (lf 13758931139) (lf 13758931139)) (node (lf 8523735087) (lf 8117414159328276348964) (lf 8523735087) (lf 8523735087)) (lf 3506559))) (node (node (node (lf 1812062219) (lf 918833288956182580) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 927853679196356684) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 1153011673955860492) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606910140) (lf 999907981678657598) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10403111059) (lf 138547525812310) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 1022401787338113038) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832853197) (lf 1153006176934510612) (lf 14832853197) (lf 14832853197)) (lf 3260709)) (node (node (lf 12684796045) (lf 927828390428917790) (lf 12684796045) (lf 12684796045)) (node (lf 4228341791) (lf 1022413883174158368) (lf 4228341791) (lf 4228341791)) (node (lf 15638257833) (lf 999920073890824218) (lf 15638257833) (lf 15638257833)) (lf 3539291)) (node (node (lf 8338730055520019054755) (lf 9371783754641110941742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 140754334187576) (lf 5436416071) (lf 5436416071)) (node (lf 16040730801) (lf 8117414160427787976742) (lf 16040730801) (lf 16040730801)) (lf 86867190202375)))) (node (node (node (node (lf 1204357) (lf 102263507337260) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 8486340042399976734772) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 140752723623998) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1153025970023153712) (lf 974947) (lf 974947))) (node (node (lf 81604190059559036492267526) (lf 102263641784378) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 9371927887421373104206) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 7305586271203111387150) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 140752388145222) (lf 3162371) (lf 3162371))) (node (node (lf 86871553228934) (lf 1135033558861054054) (lf 86871553228934) (lf 86871553228934)) (node (lf 104465954128022) (lf 1022408384810631188) (lf 104465954128022) (lf 104465954128022)) (node (lf 23623073824) (lf 7305631311597431685142) (lf 23623073824) (lf 23623073824)) (lf 3178809)) (node (node (lf 34636696838159) (lf 1026916379263352876) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228358201) (lf 1022425978070679588) (lf 4228358201) (lf 4228358201)) (node (lf 1941675) (lf 8117414157129253093408) (lf 1941675) (lf 1941675)) (lf 3342697))) (node (node (node (lf 565253) (lf 126452897726508) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 9298185932829023305780) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 140754334302278) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 999906881764360248) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842271574514024582) (lf 981896877879017548) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288703017) (lf 9372081016405773746266) (lf 3288703017) (lf 3288703017)) (node (lf 1540295949585891398) (lf 6936723447322287325198) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3260685)) (node (node (lf 14698143899) (lf 1026907583170314270) (lf 14698143899) (lf 14698143899)) (node (lf 94905178115550791936065562) (lf 1022407285433204758) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108474179749) (lf 999903580947726358) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 122606218076311) (lf 981896874993221676) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 124809469280294) (lf 4765294659) (lf 4765294659)) (node (lf 8389500973) (lf 1044957170078908448) (lf 8389500973) (lf 8389500973)) (lf 3375485))) (node (node (node (lf 335889) (lf 981880382318559239) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 1135009369000951866) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 140754334580840) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2089211) (lf 8117459208518689669180) (lf 2089211) (lf 2089211))) (node (node (lf 10805715085) (lf 1035941172919189582) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1022421578413490188) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8117504219226196017166) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 10403094669) (lf 7600896314765679738910) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860085) (lf 1022420479841370138) (lf 68723570860085) (lf 68723570860085)) (node (lf 1044962122311188646) (lf 999887088541499418) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244369)) (node (node (lf 270367) (lf 1144039658134208556) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 140752723509296) (lf 1630279) (lf 1630279)) (node (lf 1958095) (lf 1153025969217847332) (lf 1958095) (lf 1958095)) (lf 139647037456389))) (node (node (node (lf 10403045515) (lf 981883683739484212) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1026932871938097228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297806) (lf 999900281741705228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2089087) (lf 999920076306743358) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 1026940570868416602) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1022413881966198798) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353243) (lf 999890386673778708) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 846764701211852940) (lf 9298086841542593069086) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341855) (lf 1022424878290599968) (lf 8523341855) (lf 8523341855)) (node (lf 1908905) (lf 999889287967440928) (lf 1908905) (lf 1908905)) (lf 3440993)) (node (node (lf 88255274378863047984037892) (lf 9371864819434403758126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1130511271226540092) (lf 7047094345) (lf 7047094345)) (node (lf 17248919729) (lf 999907980068044838) (lf 17248919729) (lf 17248919729)) (lf 981871589245796382))))) (node (node (node (node (node (lf 155653) (lf 1035914784774340638) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 1135002771931185198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107521091) (lf 1130524465366270012) (lf 6107521091) (lf 6107521091)) (node (lf 17248690353) (lf 1153042462026727462) (lf 17248690353) (lf 17248690353))) (node (node (lf 7453250302387237781643) (lf 1035926879402246196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 8486484170782192386124) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 1153025967607234572) (lf 5436465229) (lf 5436465229)) (node (lf 14093884496544902529086) (lf 999907982081310788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1243022085866012676) (lf 1144034161046044762) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 846777897163456660) (lf 1022431474152505358) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202699612367) (lf 1153024868632461332) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)) (node (node (lf 990895282853150860) (lf 1144001175227121694) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819325103) (lf 138003608764448) (lf 12819325103) (lf 12819325103)) (node (lf 909387) (lf 6936768493214165762080) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 1335431) (lf 113258623778860) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 9298077846437966217268) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 124809469526084) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 1153042462697816112) (lf 811059) (lf 811059))) (node (node (lf 96216999387275) (lf 1026922978682372154) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 1135026961187029078) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698569923) (lf 999883789201260558) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 1144052852273938437) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 1022424877485293588) (lf 3825639449) (lf 3825639449)) (node (lf 1876195) (lf 999889287296352278) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 88521357615247) (lf 981883680853491756) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228259873) (lf 140752723410980) (lf 4228259873) (lf 4228259873)) (node (lf 1859787) (lf 999903581618815008) (lf 1859787) (lf 1859787)) (lf 3539307))) (node (node (node (lf 1105927) (lf 139647037456428) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 918836584336949306) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 140752723771472) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105577) (lf 8560280143281303289912) (lf 2105577) (lf 2105577))) (node (node (lf 5435957263) (lf 1035940073407561804) (lf 5435957263) (lf 5435957263)) (node (lf 97318457376912) (lf 1022395190134030348) (lf 97318457376912) (lf 97318457376912)) (node (lf 1794139) (lf 1153022669206519822) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 14698373275) (lf 7600842271570151194654) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 1022424877619511318) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 999907978994302998) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 122606218043535) (lf 1026933971449659436) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161633475) (lf 1022418282294476848) (lf 14161633475) (lf 14161633475)) (node (lf 16980484325) (lf 999895885305741348) (lf 16980484325) (lf 16980484325)) (lf 3506557))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 9371927876426256826426) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 999881590043754508) (lf 122609573945543) (lf 122609573945543)) (node (lf 14020088513050675347548) (lf 999920076172525628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14027202705) (lf 1144027564110495822) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 124809469067276) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224362949183415074970) (lf 1044957168870948878) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 14832607387) (lf 9297996769550045495326) (lf 14832607387) (lf 14832607387)) (node (lf 68723570810925) (lf 124809469181978) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282128667113555558440) (lf 1153018271965249562) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473751)) (node (node (lf 2617548835) (lf 7527109347266800336942) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1022425979412856888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718415) (lf 999920074561912868) (lf 17114718415) (lf 17114718415)) (lf 810734803271188510)))) (node (node (node (node (lf 548871) (lf 1144001175226662917) (lf 548871) (lf 548871)) (node (lf 1026919682362613892) (lf 9298185929530488422446) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698520779) (lf 1130531062436134972) (lf 14698520779) (lf 14698520779)) (node (lf 1153052362329948336) (lf 999900284157624368) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 9887797121270128132100) (lf 1144013269854748679) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 9371972922318135263308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396576851988690042896) (lf 1153035863212032012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153061709118554302) (lf 999920076709396548) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1482901) (lf 1035953267681312868) (lf 1482901) (lf 1482901)) (node (lf 12819308695) (lf 140752723230734) (lf 12819308695) (lf 12819308695)) (node (lf 139652943790286) (lf 1153035863748902932) (lf 139652943790286) (lf 139652943790286)) (lf 3440943)) (node (node (lf 34636831121435) (lf 8486529181489698734110) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 1022408385884373028) (lf 140200551866543) (lf 140200551866543)) (node (lf 1007659) (lf 6936804522011184791584) (lf 1007659) (lf 1007659)) (lf 3539301))) (node (node (node (lf 1597579) (lf 119855693643820) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 9298086853637220974644) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 140754334285892) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056403) (lf 7674692312553558081592) (lf 2056403) (lf 2056403))) (node (node (lf 96217938911371) (lf 1135009369739460666) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 1135033558256894038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728661) (lf 8117288046444081840142) (lf 1728661) (lf 1728661)) (node (lf 3227913) (lf 140753059430504) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 783713199668428830) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 124809469132820) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 1153018271696814102) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 105014166282391) (lf 918836583665713196) (lf 105014166282391) (lf 105014166282391)) (node (lf 3825606689) (lf 1022420480646676518) (lf 3825606689) (lf 3825606689)) (node (lf 1663147) (lf 999907979665391648) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 581639) (lf 837765197262700590) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 9298077849736501100602) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 140752723869788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17181769912) (lf 8117423179721670639676) (lf 17181769912) (lf 17181769912))) (node (node (lf 3288604689) (lf 1135019264605519879) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 1022405085738827788) (lf 3959840787) (lf 3959840787)) (node (lf 12765696388745191309338) (lf 8117423154432903200782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178773)) (node (node (lf 120409073868947) (lf 9371729702649489375262) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 124809469149206) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 1153035863883120662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 8191075032088930599054) (lf 138546787303468) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1022425978875985968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927759) (lf 1153022670682914852) (lf 7449927759) (lf 7449927759)) (lf 3408255))) (node (node (node (lf 92368641507460) (lf 1144009971924451374) (lf 92368641507460) (lf 92368641507460)) (node (lf 33538393350181) (lf 9298194943326812946490) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 7674584201973245181964) (lf 113813078204559) (lf 113813078204559)) (node (lf 114852565098911132447113276) (lf 140752388063292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1812127763) (lf 126452763508822) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 140754333827084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8389369947) (lf 999881590580625428) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 12684894349) (lf 8043699237328807100446) (lf 12684894349) (lf 12684894349)) (node (lf 138551150198964) (lf 140754333941786) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257893) (lf 999903581216161818) (lf 15638257893) (lf 15638257893)) (lf 3440987)) (node (node (lf 11476983971) (lf 8412553062806469427246) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 138003608961080) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927409) (lf 1153018272770555942) (lf 16040927409) (lf 16040927409)) (lf 837756401169678366)))) (node (node (node (node (lf 286739) (lf 95666437472300) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7600896326860307644468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1022431477373730878) (lf 13893197963) (lf 13893197963)) (node (lf 958563) (lf 999902483180912688) (lf 958563) (lf 958563))) (node (node (lf 918813498284261508) (lf 927843786745823290) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 1144027563506188366) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 999880490666328078) (lf 14027432081) (lf 14027432081)) (node (lf 17249067261) (lf 999920076843614278) (lf 17249067261) (lf 17249067261))) (node (node (lf 84023517438318590189256710) (lf 1144039658604183652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12013854871) (lf 1022401787740766228) (lf 12013854871) (lf 12013854871)) (node (lf 139652943691934) (lf 999883789738131478) (lf 139652943691934) (lf 139652943691934)) (lf 3375413)) (node (node (lf 17044242358287) (lf 9371981904228622581790) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 1130506871569350692) (lf 17114325151) (lf 17114325151)) (node (lf 1941731) (lf 1153022670414479392) (lf 1941731) (lf 1941731)) (lf 3178857))) (node (node (node (lf 106501) (lf 125353386082348) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 8486484157588052852788) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 138003609075782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1728691) (lf 7674701319752812838968) (lf 1728691) (lf 1728691))) (node (node (lf 7600770206283894702214) (lf 1144016568994218042) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 9298185953719744233562) (lf 1450033) (lf 1450033)) (node (lf 120960373522580) (lf 6936714440123032567822) (lf 120960373522580) (lf 120960373522580)) (lf 3178765)) (node (node (lf 10671579283) (lf 927828389891768350) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 140752723279892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280612) (lf 999902481436082198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 122608365609119) (lf 1135009369000722476) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441185969645944864) (lf 1022425978204897318) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7315693645) (lf 1153035864554209312) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 1630343) (lf 95666437799982) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 9298086856935755857978) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 17181728990) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 8117450201319434911804) (lf 1007707) (lf 1007707))) (node (node (lf 10805715087) (lf 113258758062158) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 1022418279878557708) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 1153029266276384782) (lf 122610379350171) (lf 122610379350171)) (lf 3293461)) (node (node (lf 10805797005) (lf 9297969747952281223198) (lf 10805797005) (lf 10805797005)) (node (lf 4094124077) (lf 1022405086678351898) (lf 4094124077) (lf 4094124077)) (node (lf 131407143297191) (lf 140752387751958) (lf 131407143297191) (lf 131407143297191)) (lf 3490127)) (node (node (lf 8191210140077751713934) (lf 1144034160575987756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369543875) (lf 138003608895536) (lf 15369543875) (lf 15369543875)) (node (lf 7449731119) (lf 999902482375606308) (lf 7449731119) (lf 7449731119)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 918833289090400308) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 8043708269816829296716) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 999890386136907788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153060609606779068) (lf 1153030369009254462) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 139646903238742) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1022405085873045518) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 999887088138846228) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 14832279693) (lf 8043708244528061857822) (lf 14832279693) (lf 14832279693)) (node (lf 8523341883) (lf 1022418281220735008) (lf 8523341883) (lf 8523341883)) (node (lf 15638257833) (lf 140752387784730) (lf 15638257833) (lf 15638257833)) (lf 3318163)) (node (node (lf 1351717) (lf 918829987267182638) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1022421581634715708) (lf 7047028807) (lf 7047028807)) (node (lf 15906709713) (lf 1153024869840420902) (lf 15906709713) (lf 15906709713)) (lf 86870478995486)))) (node (node (node (node (lf 1335429) (lf 102258474057735) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 9297996781644673400884) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140427) (lf 140754334236734) (lf 51132727140427) (lf 51132727140427)) (node (lf 974931) (lf 1153029268558086192) (lf 974931) (lf 974931))) (node (node (lf 81605370651179753903570950) (lf 981886982274367546) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 9298185947122674466894) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 8117243010447808053262) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 999920077514702928) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 1135033558995271782) (lf 1677910037) (lf 1677910037)) (node (lf 101167016493206) (lf 1022413882368851988) (lf 101167016493206) (lf 101167016493206)) (node (lf 193520221159456) (lf 8117288050842128351254) (lf 193520221159456) (lf 193520221159456)) (lf 3277113)) (node (node (lf 10551816850933027127318) (lf 1135002771930857516) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228358193) (lf 1022431475628900388) (lf 4228358193) (lf 4228358193)) (node (lf 1958115) (lf 999902482107170848) (lf 1958115) (lf 1958115)) (lf 3359083))) (node (node (node (lf 1155205) (lf 138547391594540) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 9371972909123995729972) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 1022438075651555408) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564533) (lf 999907981276004408) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 981896878013235276) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 9298194966416557129828) (lf 3288702993) (lf 3288702993)) (node (lf 1540278906820018198) (lf 999890386271125518) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3293453)) (node (node (lf 12550627475) (lf 1035914782559272990) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1022408384944848918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1062977070778040516) (lf 1153025968278323222) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3260741)) (node (node (lf 105014032031887) (lf 1026932871938015276) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 138003608813606) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 140752387833888) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 598033) (lf 981880385338818606) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 1144016568389910586) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 999877191997177868) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056411) (lf 999907981544439868) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 1035941173053407310) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1022424876948422668) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 999913476015652878) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 12684845205) (lf 837756397881344030) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860077) (lf 1022424877887946778) (lf 68723570860077) (lf 68723570860077)) (node (lf 1071983720075411622) (lf 8560009910810986151962) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260753)) (node (node (lf 270361) (lf 1144040757645852716) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 140754334122032) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958063) (lf 1153029267752779812) (lf 1958063) (lf 1958063)) (lf 86870344433694))) (node (node (node (lf 11476787339) (lf 981883680853491719) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 1035940071327055948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125265038) (lf 1153022669072302092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1720444884832141422) (lf 1153042463637340222) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7748434236364146507923) (lf 1035947769988956250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571364) (lf 1022418280012775438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16980353229) (lf 1153018271562596372) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 990879889287708812) (lf 9371873817837565493278) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638576082975) (lf 1022425977802244128) (lf 34638576082975) (lf 34638576082975)) (node (lf 909421) (lf 1153011675298037792) (lf 909421) (lf 909421)) (lf 3473761)) (node (node (lf 88255274414891845003001860) (lf 8486430111093989425198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1022425979681292348) (lf 1663051) (lf 1663051)) (node (lf 15906513073) (lf 1153030367398641702) (lf 15906513073) (lf 15906513073)) (lf 1026907585385365534))))) (node (node (node (node (node (lf 90119) (lf 1134993976442454046) (lf 90119) (lf 90119)) (node (lf 1026913085091496068) (lf 1144009971320143918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107521035) (lf 124809469460540) (lf 6107521035) (lf 6107521035)) (node (lf 1153052362330144976) (lf 140752387883046) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1155085) (lf 1135006071070359604) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9298140910026889052236) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465225) (lf 999906878811570188) (lf 5436465225) (lf 5436465225)) (node (lf 141304358756543) (lf 8560181070686570725444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1243022086067363844) (lf 1144034160575987719) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308723) (lf 1022438071222370318) (lf 12819308723) (lf 12819308723)) (node (lf 122610245034143) (lf 999903580813508628) (lf 122610245034143) (lf 122610245034143)) (lf 3522861)) (node (node (lf 1302559) (lf 8412697169198452523038) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1044959918857977888) (lf 12819325087) (lf 12819325087)) (node (lf 909355) (lf 7010555469509138186272) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 1597575) (lf 113258757996588) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9371864822732938641460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 138003609059396) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 140752387964976) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 1035930177802911802) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1144034160575987798) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 1153006176531857422) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 1044957174105440348) (lf 3383707) (lf 3383707))) (node (node (lf 3825475609) (lf 1144052852743716988) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1022425976996937748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 1153011674626949142) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 105014166282395) (lf 1026919677798285356) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094107697) (lf 140754334023716) (lf 4094107697) (lf 4094107697)) (node (lf 1859755) (lf 1153025968949411872) (lf 1859755) (lf 1859755)) (lf 3285391))) (node (node (node (lf 122887) (lf 810743599364210734) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 8043699252721969889338) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 140754334384208) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248886969) (lf 140752388030520) (lf 17248886969) (lf 17248886969))) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1022398488668962828) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 7010609502809062080526) (lf 51133398212635) (lf 51133398212635)) (lf 3260687)) (node (node (lf 102815008776339) (lf 783713202352799774) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 1022425977131155478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029942616103) (lf 1153030366324899862) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 122608365592727) (lf 119852807929900) (lf 122608365592727) (lf 122608365592727)) (node (lf 8338874188302428700867) (lf 1022420481317765168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 1153018272636338212) (lf 15906676941) (lf 15906676941)) (lf 3539325))) (node (node (node (lf 1187973) (lf 1135002772669693998) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 8486529196882861523002) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1153003977374351372) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020088513050675347516) (lf 8560280145480326545468) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 119855827861590) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 138003608600588) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 140752387686414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 10805747853) (lf 9371783745845017919518) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 138003608715290) (lf 12685107381) (lf 12685107381)) (node (lf 1621353597059530792) (lf 999900282681229338) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490135)) (node (node (lf 11208532131) (lf 7600896323561772761134) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1022431476971077688) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718383) (lf 8560280132286187012132) (lf 17114718383) (lf 17114718383)) (lf 810734797835190279)))) (node (node (node (node (lf 155659) (lf 1144001175697211422) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9371972905825460846638) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 140752723607612) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362061512880) (lf 1153022671488221232) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 9887797121270329483268) (lf 1144013270459334708) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 9298194953222417596492) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 999920072951300108) (lf 14027448525) (lf 14027448525)) (node (lf 1153061709118423230) (lf 1153042464039993412) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1237015) (lf 1135032459349426276) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 140747018821646) (lf 12416508055) (lf 12416508055)) (node (lf 122610177917086) (lf 999920073488171028) (lf 122610177917086) (lf 122610177917086)) (lf 3457327)) (node (node (lf 18144022421519) (lf 9298185920734395400222) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866527) (lf 1022413883442593828) (lf 140200551866527) (lf 140200551866527)) (node (lf 614443) (lf 7010591498306157215776) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 1335443) (lf 119855827861548) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 1135006070466068532) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 1022431477910601798) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056371) (lf 8117414170323392626744) (lf 2056371) (lf 2056371))) (node (node (lf 113810124955787) (lf 1144016568389681157) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 1144040757645852758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810629) (lf 999887087736193038) (lf 1810629) (lf 1810629)) (lf 3260681)) (node (node (lf 50031738707979) (lf 810734797835304990) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 138003608666132) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 999900282412793878) (lf 59930430971973) (lf 59930430971973)) (lf 3375425)) (node (node (lf 122606352326807) (lf 981886979388424236) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806195463340117327904) (lf 1130506871703568422) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 9224444023323630321834) (lf 1153030366995988512) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 1171591) (lf 918829990421299246) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 9371864826031473524794) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 140754334482524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056315) (lf 999903583497863228) (lf 2056315) (lf 2056315))) (node (node (lf 5436088337) (lf 1135019265344110668) (lf 5436088337) (lf 5436088337)) (node (lf 1482931) (lf 1022407284762116108) (lf 1482931) (lf 1482931)) (node (lf 104576584816600607743361050) (lf 999903580410855438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 120409073868939) (lf 6862999530218191224862) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 138003608682518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 999920073622388758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490125)) (node (node (lf 8191210140627843104918) (lf 139646433148972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 1022431476434206768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927727) (lf 7010609514903689986084) (lf 7449927727) (lf 7449927727)) (lf 3441023))) (node (node (node (lf 1006739467) (lf 837768495663366196) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 9371981919621785370682) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491847) (lf 8117306059743079727116) (lf 131406606491847) (lf 131406606491847)) (node (lf 141304224522429) (lf 1153049060572987452) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 126452897726550) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 1022398488803180558) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725718605901) (lf 1153003977911222292) (lf 68725718605901) (lf 68725718605901)) (lf 3195173)) (node (node (lf 14832377997) (lf 9298077834343338311710) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 1022407286104293408) (lf 1564735) (lf 1564735)) (node (lf 128108608659625) (lf 1153025968546758682) (lf 128108608659625) (lf 128108608659625)) (lf 3473755)) (node (node (lf 12013854883) (lf 8486340039101441851438) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250566) (lf 1044959920468590648) (lf 126457663250566) (lf 126457663250566)) (node (lf 17248936145) (lf 999900283486535718) (lf 17248936145) (lf 17248936145)) (lf 918821194462494750)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972404780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 8043618184630142189620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504387) (lf 124809469476926) (lf 14698504387) (lf 14698504387)) (node (lf 958547) (lf 1153024870511509552) (lf 958547) (lf 958547))) (node (node (lf 1171471) (lf 927843786880041018) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8412697195586731589710) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912791199888) (lf 1153002877996924942) (lf 114912791199888) (lf 114912791199888)) (node (lf 2105599) (lf 1153042464174211142) (lf 2105599) (lf 2105599))) (node (node (lf 10256777027746147745798) (lf 1144039658134208519) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 1022405086275698708) (lf 12819161239) (lf 12819161239)) (node (lf 6241787937) (lf 1153006177068728342) (lf 6241787937) (lf 6241787937)) (lf 3424565)) (node (node (lf 34636696870935) (lf 9372080983420424912926) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551768223) (lf 1022421580024102948) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056429) (lf 7010609512704666730528) (lf 2056429) (lf 2056429)) (lf 3260777))) (node (node (node (lf 172037) (lf 126452763508780) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 9298140896832749518900) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1044959921408114758) (lf 114912724082885) (lf 114912724082885)) (node (lf 137454121795762) (lf 999903583229427768) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 7600842263877932630150) (lf 927853682484691020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 9371972930014716657754) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 999889286759481358) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 10671579275) (lf 86867190317086) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1022401787874983958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076771388835266596) (lf 1153024868766679062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)) (node (node (lf 87421577519247) (lf 1144016568389681196) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969377509408) (lf 1022431475763118118) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7315693613) (lf 999920074293477408) (lf 7315693613) (lf 7315693613)) (lf 3187075))) (node (node (node (lf 139271) (lf 95666572017710) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 981886979388653626) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 17181925598) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007675) (lf 999906882032795708) (lf 1007675) (lf 1007675))) (node (node (lf 11879456911) (lf 981897977524863054) (lf 11879456911) (lf 11879456911)) (node (lf 1532083) (lf 1022420478901846028) (lf 1532083) (lf 1532083)) (node (lf 121510733373595) (lf 999907978457432078) (lf 121510733373595) (lf 121510733373595)) (lf 3326229)) (node (node (lf 12684894363) (lf 9371756724247253647390) (lf 12684894363) (lf 12684894363)) (node (lf 8389107771) (lf 1022407285701640218) (lf 8389107771) (lf 8389107771)) (node (lf 1071984270166999238) (lf 6125039693076896153626) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3178833)) (node (node (lf 1318945) (lf 1035953265466703916) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 1044959919931719728) (lf 15369609413) (lf 15369609413)) (node (lf 1958119) (lf 1153024869706203172) (lf 1958119) (lf 1958119)) (lf 98965106622469))) (node (node (node (lf 10403029131) (lf 927840488345157684) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 9371873843126332932172) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 999895883695128588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445872513899808129212) (lf 999913479236878398) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161207443) (lf 139647037456470) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 1022407284896333838) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810651) (lf 1153009475469443092) (lf 1810651) (lf 1810651)) (lf 3162407)) (node (node (lf 14832607381) (lf 8412643126002923978782) (lf 14832607381) (lf 14832607381)) (node (lf 4228243487) (lf 1022420480244023328) (lf 4228243487) (lf 4228243487)) (node (lf 1908965) (lf 6936714450018637217824) (lf 1908965) (lf 1908965)) (lf 3375457)) (node (node (lf 55528894341157) (lf 8043699246124900122670) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1130507972691607612) (lf 5436416069) (lf 5436416069)) (node (lf 15906709681) (lf 999903582021468198) (lf 15906709681) (lf 15906709681)) (lf 981871589111578654)))) (node (node (node (node (lf 1597573) (lf 102263641554988) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 9371783757939645825076) (lf 15503532199) (lf 15503532199)) (node (lf 44535388921869) (lf 1022425980218163268) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1153030368069730352) (lf 974899) (lf 974899))) (node (node (lf 81605370723237347941498886) (lf 981886979388424199) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 9371972923417646891086) (lf 105015105904807) (lf 105015105904807)) (node (lf 1794259) (lf 999881590177972238) (lf 1794259) (lf 1794259)) (node (lf 3416479) (lf 1153042464845299792) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 1144040758115811430) (lf 2214797335) (lf 2214797335)) (node (lf 104465954029718) (lf 1022418280415428628) (lf 104465954029718) (lf 104465954029718)) (node (lf 23622975520) (lf 999887088273063958) (lf 23622975520) (lf 23622975520)) (lf 3309881)) (node (node (lf 10551816850933027127310) (lf 837768490630152236) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228358177) (lf 1022438072698765348) (lf 4228358177) (lf 4228358177)) (node (lf 2056431) (lf 1153024869437767712) (lf 2056431) (lf 2056431)) (lf 3391851))) (node (node (node (lf 1220741) (lf 138547525812268) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 9371981916323250487348) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 124809469624400) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 999913478834225208) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140973581) (lf 1026932874152804428) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 9371981942711529554020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540295949585891350) (lf 1153012773601722382) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3326221)) (node (node (lf 14698111123) (lf 1134993975837818910) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 1022413882503069718) (lf 105016045559987) (lf 105016045559987)) (node (lf 1062977070778040484) (lf 8117450180428713984022) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293509)) (node (node (lf 122606218076303) (lf 1135019264605519916) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 1044959919260631078) (lf 13624713411) (lf 13624713411)) (node (lf 1941733) (lf 6936723459416915230756) (lf 1941733) (lf 1941733)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 1026916381478387758) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 8412697184591615311930) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 1152999579327774732) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056379) (lf 1153030368875036732) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 1135020364721520718) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1022425976460066828) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 1153035863346249742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 14832328853) (lf 8043618172535514284062) (lf 14832328853) (lf 14832328853)) (node (lf 4094074925) (lf 1022425977399590938) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 1153009475872096282) (lf 1908841) (lf 1908841)) (lf 3342673)) (node (node (lf 270353) (lf 1144052852273938476) (lf 270353) (lf 270353)) (node (lf 56630687883331) (lf 1022420481854636088) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114718439) (lf 999907979933827108) (lf 17114718439) (lf 17114718439)) (lf 86870478651422))) (node (node (node (lf 13624270987) (lf 981883683873701940) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1135019264605601868) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 7010609501709550452748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 14093884496544902529086) (lf 140752388079678) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 1130506870092955662) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1810637) (lf 999900282278576148) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 990895282853200020) (lf 1026907583170658334) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705583) (lf 1022431475360464928) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 999890387479085088) (lf 893003) (lf 893003)) (lf 3490145)) (node (node (lf 99517145063587) (lf 9298086850338686091310) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302231115) (lf 1130512370738184252) (lf 5302231115) (lf 5302231115)) (node (lf 17248886993) (lf 999913477626265638) (lf 17248886993) (lf 17248886993)) (lf 1026907585519583262))))) (node (node (node (node (node (lf 155655) (lf 1134993975837704199) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 9298140893534214635566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 138003608993852) (lf 13893214411) (lf 13893214411)) (node (lf 1153052362330144944) (lf 6936804530807277813808) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 9887652990688889487364) (lf 1135006071204577332) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 9371927886321861476428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 1153029266142167052) (lf 5436465169) (lf 5436465169)) (node (lf 140203773386943) (lf 999913479639531588) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147925139) (lf 1144034161180262490) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 124809469083662) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612319) (lf 1153025968144105492) (lf 140202699612319) (lf 140202699612319)) (lf 3359023)) (node (node (lf 18144022454295) (lf 8486484145493424947230) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325179) (lf 140752723378208) (lf 17114325179) (lf 17114325179)) (node (lf 811083) (lf 999895885037305888) (lf 811083) (lf 811083)) (lf 3457381))) (node (node (node (lf 1204363) (lf 8926183468) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8043708256622689763380) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1044959921273897028) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 1153049059767681072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124972175) (lf 1035930177937129530) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 1135032458745249878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1810643) (lf 6125039686479826386958) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 140752388325468) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1144052852273938439) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 1022431474555158548) (lf 1515701) (lf 1515701)) (node (lf 1859779) (lf 999890386807996438) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 122606352326811) (lf 1135006070465789996) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094107681) (lf 1022413883576811558) (lf 4094107681) (lf 4094107681)) (node (lf 2056395) (lf 8117450185926272122912) (lf 2056395) (lf 2056395)) (lf 3482023))) (node (node (node (lf 188423) (lf 810743599498428462) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 8412634134196832010298) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 138003609256028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105529) (lf 7231979464182001549372) (lf 2105529) (lf 2105529))) (node (node (lf 3288473613) (lf 1135019264605519877) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388745191374922) (lf 999902480899211278) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293455)) (node (node (lf 102815008776331) (lf 8043564129339985739806) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 1022431474689376278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 8117504223624242528278) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 122608365592719) (lf 125351037157420) (lf 122608365592719) (lf 122608365592719)) (node (lf 1613893) (lf 1022421580829409328) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 6936804524210208047140) (lf 16980484301) (lf 16980484301)) (lf 3359103))) (node (node (node (lf 1384581) (lf 1144009971790233646) (lf 1384581) (lf 1384581)) (node (lf 837765199679471754) (lf 9298185936127558189114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609573945487) (lf 1153009474932572172) (lf 122609573945487) (lf 122609573945487)) (node (lf 14020088513050675216444) (lf 1153042463503122492) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 125353251864662) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 1044959917515800588) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 1153049057485979662) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 12684894357) (lf 7600977379558972555294) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1044959918455324698) (lf 16980091067) (lf 16980091067)) (node (lf 1621353596925313064) (lf 7010609509406131847194) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3359067)) (node (node (lf 11476967587) (lf 837765193974366254) (lf 11476967587) (lf 11476967587)) (node (lf 113263053914246) (lf 1022438074040942648) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040714415) (lf 1153042461892509732) (lf 16040714415) (lf 16040714415)) (lf 810734803405406238)))) (node (node (node (node (lf 286731) (lf 1144001175226662919) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 9372080992216517935150) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198019) (lf 140754334220348) (lf 13893198019) (lf 13893198019)) (node (lf 1153051262549885104) (lf 7010609521500759752752) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 13758472331) (lf 918836587491065914) (lf 13758472331) (lf 13758472331)) (node (lf 105015240155307) (lf 9371981929517390020684) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 1153042460281896972) (lf 114912858316945) (lf 114912858316945)) (node (lf 1148555359906676926) (lf 8117504250012521594950) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 47830836387863) (lf 1135032459483644004) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819259559) (lf 140754333843470) (lf 12819259559) (lf 12819259559)) (node (lf 139652943790238) (lf 1153042460818767892) (lf 139652943790238) (lf 139652943790238)) (lf 3522863)) (node (node (lf 34636831121431) (lf 9371972897029367824414) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819226783) (lf 1022418281489170468) (lf 12819226783) (lf 12819226783)) (node (lf 109412288176133264657432618) (lf 7674674284960909033504) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615))) (node (node (node (lf 1597603) (lf 125353251864620) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1144013269855027252) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468941) (lf 1022438074980466758) (lf 59929625468941) (lf 59929625468941)) (node (lf 1859795) (lf 999902483717783608) (lf 1859795) (lf 1859795))) (node (node (lf 113811198828687) (lf 1144016568860000314) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 1144052852273938518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810581) (lf 8560009904213916385294) (lf 1810581) (lf 1810581)) (lf 3293449)) (node (node (lf 10404224882845061103626) (lf 837756396002181150) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638710399003) (lf 1044959918052671508) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 1153022669743390742) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 105014166282383) (lf 1026922976333217836) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969646010416) (lf 1022421580158320678) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1941613) (lf 8117504229121800667168) (lf 1941613) (lf 1941613)) (lf 3506547))) (node (node (node (lf 1237127) (lf 927837189676056622) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 8043708259921224646714) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 127558584352872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1024123) (lf 8560145037491505184828) (lf 1024123) (lf 1024123))) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1022408384273760268) (lf 12550840499) (lf 12550840499)) (node (lf 12765696388194831515674) (lf 8117450176030667472910) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227925)) (node (node (lf 8043618172539877081226) (lf 7600869293167915466782) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 1044959918186889238) (lf 1548349) (lf 1548349)) (node (lf 131407277777095) (lf 1153042460952985622) (lf 131407277777095) (lf 131407277777095)) (lf 3408207)) (node (node (lf 8191210140627843104910) (lf 1026940568519524396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953940561512800755716) (lf 1022438073504071728) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523735119) (lf 7305757420083579682852) (lf 8523735119) (lf 8523735119)) (lf 3473791))) (node (node (node (lf 1812045835) (lf 837768495797583924) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 9372080998813587701818) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439662223) (lf 999889286625263628) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153060609606910172) (lf 1153029269497610302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10403094675) (lf 138547391594582) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1022399588314824718) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369933) (lf 999883789603913748) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 14832607393) (lf 9371864810638310735902) (lf 14832607393) (lf 14832607393)) (node (lf 4228341807) (lf 1022408385615937568) (lf 4228341807) (lf 4228341807)) (node (lf 1908967) (lf 1153030366593335322) (lf 1908967) (lf 1908967)) (lf 3490139)) (node (node (lf 12013887651) (lf 9297996778346138517550) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 140752723574840) (lf 4899528773) (lf 4899528773)) (node (lf 17248936113) (lf 1153022670817132582) (lf 17248936113) (lf 17248936113)) (lf 927828393717252126)))) (node (node (node (node (lf 1138821) (lf 98965106622508) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 8412553066105004310580) (lf 11342766243) (lf 11342766243)) (node (lf 14698504331) (lf 138003609010238) (lf 14698504331) (lf 14698504331)) (node (lf 958515) (lf 999903582692556848) (lf 958515) (lf 958515))) (node (node (lf 43433863667727) (lf 102260353220615) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 9298140911126400680014) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 6124994650483552600078) (lf 1728595) (lf 1728595)) (node (lf 2105597) (lf 1044957172629045318) (lf 2105597) (lf 2105597))) (node (node (lf 10671546515) (lf 1144039658738401380) (lf 10671546515) (lf 10671546515)) (node (lf 104465954128038) (lf 1022407285298987028) (lf 104465954128038) (lf 104465954128038)) (node (lf 23623073872) (lf 6125039690877872898070) (lf 23623073872) (lf 23623073872)) (lf 3473717)) (node (node (lf 34636696870927) (lf 837765192095219756) (lf 34636696870927) (lf 34636696870927)) (node (lf 1144019321196232862) (lf 1022424878559035428) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1941707) (lf 7674692299359418548256) (lf 1941707) (lf 1941707)) (lf 3309929))) (node (node (node (lf 303109) (lf 126450682658823) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 9371927873127721943092) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 140752723689542) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566565) (lf 1153025970560024632) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842271574581174406) (lf 112159246434380) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 9298194960918998990938) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 1153011674090078222) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 12550660251) (lf 981871586225520670) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 1022405086409916438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 130307766132901) (lf 8117423158830949711894) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 105014032031895) (lf 112155958018092) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 1022438072832983078) (lf 1597507) (lf 1597507)) (node (lf 8389501005) (lf 1153042461624074272) (lf 8389501005) (lf 8389501005)) (lf 3219847))) (node (node (node (lf 204817) (lf 981880385204600878) (lf 204817) (lf 204817)) (node (lf 3020251171) (lf 1035930175722405946) (lf 3020251171) (lf 3020251171)) (node (lf 43435743043599) (lf 140753059471464) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072827) (lf 1153029269363392572) (lf 2072827) (lf 2072827))) (node (node (lf 14026940559) (lf 1026933973798649934) (lf 14026940559) (lf 14026940559)) (node (lf 1466531) (lf 1130506869958737932) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 1153030365788028942) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 14832378011) (lf 7527109338470707314718) (lf 14832378011) (lf 14832378011)) (node (lf 33539064504365) (lf 1022413882771505178) (lf 33539064504365) (lf 33539064504365)) (node (lf 1071984270166999206) (lf 7305631313796454940698) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211601)) (node (node (lf 2214846489) (lf 1135032458745249836) (lf 2214846489) (lf 2214846489)) (node (lf 1026932878448541828) (lf 140749300326448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2089199) (lf 999903581887250468) (lf 2089199) (lf 2089199)) (lf 112159246352389))) (node (node (node (lf 13624254603) (lf 98965106901044) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 981896874993303628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 1153018271025725452) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1139548160517701820) (lf 1153035866567475262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013756563) (lf 1026940570734198874) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1022408384407977998) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 1153011674492731412) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 14832607373) (lf 8486430102297896402974) (lf 14832607373) (lf 14832607373)) (node (lf 8523341871) (lf 1022421579755667488) (lf 8523341871) (lf 8523341871)) (node (lf 15638241449) (lf 7010501426313609642016) (lf 15638241449) (lf 15638241449)) (lf 3408225)) (node (node (lf 88253503491431971867082756) (lf 9298077843139431333934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1022424880169648188) (lf 7047028805) (lf 7047028805)) (node (lf 17248919761) (lf 1153025969352065062) (lf 17248919761) (lf 17248919761)) (lf 981871586225405959)))) (node (node (node (node (lf 1138823) (lf 112159112134700) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 918833285802065972) (lf 11745419427) (lf 11745419427)) (node (lf 51132458688581) (lf 1022431477776384068) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007667) (lf 1153035865627951152) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590043142) (lf 981886982408585274) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 9372081009808703979598) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 1153003977508569102) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 1044957173300133968) (lf 3482023) (lf 3482023))) (node (node (lf 3825410071) (lf 1144040757645852679) (lf 3825410071) (lf 3825410071)) (node (lf 104465551376534) (lf 1130504671472320532) (lf 104465551376534) (lf 104465551376534)) (node (lf 827491) (lf 8560009908611962896406) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 10551816850933027094542) (lf 918833285130780716) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228325425) (lf 124809469263908) (lf 4228325425) (lf 4228325425)) (node (lf 1958091) (lf 7674701306558673305632) (lf 1958091) (lf 1958091)) (lf 3457387))) (node (node (node (lf 1351813) (lf 139646903238700) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 9372080995515052818484) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 138003609157712) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800663) (lf 1153035866164822072) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731791) (lf 1026932871938015239) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 9372081021903331885156) (lf 11879702697) (lf 11879702697)) (node (lf 1540295949585793046) (lf 1153018271159943182) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3162383)) (node (node (lf 12550627467) (lf 1144001175226777630) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1022418280549646358) (lf 105016045559963) (lf 105016045559963)) (node (lf 1044961022799544484) (lf 999906879482658838) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342661)) (node (node (lf 122608365592731) (lf 1144026463994478636) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 140752723427366) (lf 13624729795) (lf 13624729795)) (node (lf 2072813) (lf 999890387747520548) (lf 2072813) (lf 2072813)) (lf 3441021))) (node (node (node (lf 1106053) (lf 1035923580733145134) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 8486484160886587736122) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945547) (lf 999880490532110348) (lf 122609573945547) (lf 122609573945547)) (node (lf 2072701) (lf 999913479102660668) (lf 2072701) (lf 2072701))) (node (node (lf 11879587985) (lf 1135020364855738446) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 999920073085517838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 12684845197) (lf 8412553054010376405022) (lf 12684845197) (lf 12684845197)) (node (lf 8389107765) (lf 1022431474957811738) (lf 8389107765) (lf 8389107765)) (node (lf 57731273498697) (lf 999889287564787738) (lf 57731273498697) (lf 57731273498697)) (lf 3408215)) (node (node (lf 10805829777) (lf 6862999539014284247086) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 1022421581366280248) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 999913477492047908) (lf 16040911055) (lf 16040911055)) (lf 783713199668314119))) (node (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 1144026463994560588) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 999902480764993548) (lf 1712209) (lf 1712209)) (node (lf 1720444884832141374) (lf 1153049060707205182) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1243006692703223812) (lf 1135026961791287386) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828761849185206420) (lf 1022424877082640398) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2072797) (lf 7010609506107596963860) (lf 2072797) (lf 2072797)) (lf 3375405)) (node (node (lf 990895282853200012) (lf 1035914782559617054) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705567) (lf 1022438072430329888) (lf 69823216705567) (lf 69823216705567)) (node (lf 892971) (lf 1153012774809681952) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 125906229436579) (lf 981880382318886958) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 1022431477239513148) (lf 6107537483) (lf 6107537483)) (node (lf 17248886961) (lf 1153035864956862502) (lf 17248886961) (lf 17248886961)) (lf 1035914784640122910))))))
set_option maxRecDepth 524288 in
private def p29761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac3d88758954f31142d380410076112c6158aeb084e22f2377c7b10ddd282e489891700d51e4632e8fe306d51c861a7865b0cb219342d3865d157e2acc53383730f2226340948a0b02be058c5b5864b0aba15e42b78abb0b9218f45538683089a1f2c54487bd07fe1da439084cf0c4a0cd25b5c65d064e0daa54dc0d700d5282e32e8a670cb62acc3c8898d02522daa3c8c659157e197453383730c9a3f14325855d0ade2aec29085c90c7a282c3c88a9a9417306c2ce864d0cb22afc32e8a6706e63f14325855d0af215bc55d8aa70c1618f42e4890f121a18b42d3806b01aa0b0423c8a0b13ae071434f820d06352a9e487890d154e2a6c248806a954f18f42e485210f231a0c3e787a70f223ec45534fc5869e16747e28fe58c92181a7e2c90f121a0acc1258fcd0642196455f865d14ce0dcc32d8ab30b3a18142b78abb0b923f1475f83ae9837196455f865d14ce0dcc60d4fe38c5215d432582f30a793f8612c835b066d3f7e2ed82ac9fbb047c25e4fdb8cae13fc33b4fd7866e3f5c2674fd9863e03c408c4f698cb217947b44fd78e521ccc3b84fd58cb217743454fd38cb613cc3374ed38cae3b4a7e2c6531f893f4606f81e08ec31ecc3b04eaf893a3aba7e7c24b1f9b038c0354fcb8e661ca27e4c7a70f211c362c7870d0e493f1e15a82889f8b0dcc3404fc38f8e1c7c33ec6510cfa18741994fbd9dfa1ee2781c65506e204a47de83350b1a3c0a7e0c499098d3efe32a812909953ef61b88ec29f771dd428d4fb98f7a1dda79fc5211e7d3e6e1bc8f9a9f6f18f42e4867a9f6b03540594fb38b4618bc2714fb187be15227a7c77d1e9d3ebe1e880309f5b123423b4fab86c23d8615a83b28f3b1da43ce8f609f53102c24e84f109c53d5e32e8eb506963adc16d82dd1ead3ae61b38eb89f4f12342234eb98cba171c75c46e18f6a1b82793cf2700b93ad632e85ab04c6099475a471d8ee61c727d2c49909791a9635286fe9f4717043024fa18bb6182a7cfc79f0b1d3e762eb86889eeb10447ba4f9b8c9e18fc33f4f558cba18cc16d82dd1eaa13927ccc65d09be18cc1a6469d8d3a1eea7a4c65307fe16dc7a44f9784be16b27cacf530b593e4e1ea84469f2304dc7bd4f8f8446155a7c6c7c90ecd3d3e32984cb0992160c7a74f8b8ca21a027c4c4ff0ce53e1e1b3865d09fe16fc33b4f858b9e1a027c1c64f0b720d8415a86691f030ecc7bfc7bb0f7a1cba3bec64f0f8e1f2c352869d0f721da47bf46a18d421df27bfc4cb099215f430a86629efb04dc7a8c3850cba3d423a4c65d05aa1d227bdc65d05aa0e141a34f6b8b723dac33d4f79893e12840184f77849a0b0a7bac5d90b593dce209840f00613dc632886631edf1c3c7b6c6510c7a172433e454d8a4215327b5c70f0cd13da61c5868a9ecf0e443454f65848608f429e4f638a4a14a41124f61898e18842c7479b8d4a1e6c2c74f5f8b1e1ee43e4879a8edf1a843b74f5d8b6e13b47adc6511df6198c774c7b90d4a1d9c3e38ee89df710042e786510c22185433d8efb098d3d663de87689eaf105c7aac41500613d4e206840900613bee77d87688f1f1e3c3e64f5185aa0d327a7c61b0cf53d36293852900613d2e31f867a8e971e9c3a54f498f961a743b487c70d4a1ee427686630c2a131a7a3c6510cf93d1616a865d070a097c79a4f438a46170c29e470f9e621f1a351c6a30e1d1a7e328869e8e171c2c3c7c7b30f1d3d0612d82869e7f0f7c2a64f3d8252356279dc7910f4e1d8a34fc25506ee1a7a796c6831e5a0a1a79cc58f0eda1c363d3879e8d3f1a0c3e7869f0e1a0ad41434749870a0d1233dc6510cf510ce26384330ece1f243a44f3785aa3cd23c9c7410f253cd609b834c9e671d9c798c7c90f713cbe3d3870c9e5b1c343d387ce9e5702e401381189e53017438d8f278f4a1ab2792c2d90c6a03d418c4f2387760fa2790c03f047a07941034f1f859e0d1278ec2cd06313c6e01e806a9e3314942a985ac9e2f07941024f1580a60efc20383e69e27117c24a4f118a46149c1eb4f0f80a209040354f0d881616b2785c05300d53c2667a868519e53c1e0b2816b0601187e311861f0c3a163c2a5879d0f7a1e32376c7b70dd91d063da87409e0b193c38f87270d4a1a843dc876f0992132c30a857d0cd53c0e31284cc9e03195c2e186709dff179c23e4efd8f921c7a77dc69d0f953be624183fd08653ace75984e49def391c63e84271c913bd605782ac9d9f147c31d85b51d9d3bce16783009de3148c29d4eef83e60acc13b4eed856609e2775c65b0816138a774c6510b9e100433d861b098d1cc635187309dcf3af43ba4ee58cd215fc1994ee38a460f542a04ee18c7216e41b186649dbf197416a83449dbb194476e4ed78ca23b5c35287b91d961c8434e87cb1dbb19fc34086110af61992765c3350c2e3b2a76dc7cb1db31ef43904ed78ca21c7c3e383350c3a19fa76ac2c706653b4e27f866e9da3147c767c1f50a693b3624185169d970cdc2bf86649d9319443b387690d4a1a743dc87cb0cc615ec33d4ec78ca2174412a867d1d8b163c3e587bd0f393b0e3298129066d3b0615a85d106ee0ebc33e8ebf8e5a3af63e487c69d7716e41b086689d7313ec33b4eb789c618cc1a54eb589c63ace25184a500613ac629285e10446156a757c4f309b93ab61fe83df08b1) (ReplayFast.packedGroup 6 0x3752804c01b002e099c327883f1032204c41a85d706aa096c163836f0b9a16b419983fb0e1940060328067058616c431c8fc32002401e802836303ea00fc6bd8dc5056a0e8c47f885ea00b18e4409883506be0ddc47f50038ade1754303500180ca019c161803f10ce3ffe41f82b503ea37127e1c38711913cc612d8e4f8cca3cc47e14e479c8e393a7fece7f0a5e39ba3a8c7a70ea13fee1bb83731091391e2978e469ff3193c31e85c90cca3fd63dc87c90f8e19ea7f9c03d0076006400b818302f23dbe269814e98731f1439883ae91ff193c7b78664875b0eb4020853b121a16cc7fa883b0b361694318803f1ece3cdc492888503ea0d745c8836b07062e541a68379026e20123c3c1f51fe51c063e98f6c8b1700f401f84db859e0d94180445b85d21e1c3d38716875b30e47fa85db075a010429d890d0b66136c159860b1ece24942c5825f070616b4156846108b5162e41d803f11520d4c79b836b1ba9136e41d85b50aba147c79b88850c760d7429987810f0a1f243d987670e0209dc129858b0b1a09642d688a905aa0e0c1a68635024e136c24b84cf11fd3fd67fa8ff79e6e22127fac0410a7624341d6855d10c630e441d8ff38c76147c2da82b504aa0d7429982771fe31e143d987008e430ad43904f5b8b42182a61cc0410a76243461c8f37807a00fc622c2cd18891c1e3e48706988b0c9c17f4c39910a07d441d4c2b83ea2e42575c22917792aee61c805c942f0a4414b834c91df017461c808c91bb176c12f8383056123262eb868a8c9b17542ab43ad8b66193449285d70c96181c34582b3072620140ec836d06420e1c1c883271152218c442865504b60b1c1a883ad06663bf439648b9807a010425984e70a2d1c8612a82868c9b010432688dd0bb2181423f848d11de232401e872111fe1d4e24e84f509651c8632883ff093213a426386838ece1f243ba85168c9b114c32685db0c0a116e032845b0929193603280671076193448c85d50586181a326c8630c7a1934325835d064e2212326c6510c960c84760453b8a4614ea22dc48d11ba173c33c847f008219341fd85ab0b3e168c205868312323edc3e787a70ea2116c04a87530e42243429dc5750a751c8648c863d0b66147c390886306ee20ec2da8ec68f3b019403382c28e430e3c01f8041055a18043908e7f1cde14bc6ec475380ca20140f085110e9f07646dd472186da0de41b988051e6e22a2341c5cf0ca215bc2aa855707b211643a9877f0fa21a041bb822310c5193601d804109fa113a2d9c65d0b3a169c2d4864d0cb2196c3908a170aba15bc55d804100761d3c3ce847f0c0216cc246844f09ce1a0a3cec03b0082169c2258c2b11911d3e55d803b0082285c2b787210b4e16c431b874f089600ec02086590f3a30ac467479d8076010432d865d1856230c44788b906e613ac7b8474f8e4216c455d803b007e010450b865b0b4e18042d9848d089e139c3ce8aeb0e9d1e7601d803f0cb22bac41f474f90463d6c41546838a3e23fc49288a9123220ec46e82590c7a17242da84010f3a1ef43a7878d0f96116c2a58683012a0a1410682ab10c516ce300856f0a3e196c32c864d0cba31142d98ff111fe2494454891910760ffc12c85c90b1e1e7c3d3876d07fe13a47e088ee9fe300f4020865b0cb2193431586370966139c7f8883f105620d441383ff0c7a3b247e04ff1807600fc5754ba58f4e1e1a575cbdb174a09b45754c45919e230c44788c9103e22e431e85c906b613ac7b54c2b988a30ac2138aea8a9317242a446ab8f621aac02e47598eb201727f7c3d908ed3fb631b85b10a3e0bfc17e81f3069e14cc3328feb8f0a1ecc3df4fe98526089236bc7b50dad1eae3de87ab0c4d3f9e2758f5a9f8b0d641ad88168d5b1ab402e46cd8f6e1b3261cc6b50d512e2607381129577285c2bc862d0b3a2e243058c39154e01ac32d865909222aea79dc3eb08f92fc61b98bf098b3013c028831e9873192450b4c1b8c761eb63d987ad0c4d1afe3da86be9817190425c8f3b0a912fc61b78a0e8d6b1edc35a4b89942e192430085790e4214ac3168aa717822fc45c483a71f8a303a5fec1c506352f0606f806a954f013c028831a942f1c84314859d0c0e1814325824b01c62a9c5e0806b1e1e014c2ab8a1712352a9e5538bc1807e010462c8ba50a5e30aa5d6c35b06b22052553c0e30c96092c159806b1e1e1674314855700a618dc2d8864b06421964326865d142e229c490835506e60ebc7bf8664942f31645e0854718711c86314859d0e42285c2ba86070c0a14ec325824b01c601040358f0f154e19746078b6b86c20d5440e4aa78b3a18a42ab80530cba246c4558aa706a620f2553cc0b175a151c5fe4a8181c201aa50bc7210cba285c607836106aa26ba50bc7210cba299c4eb8353181d1e461af8355142d1c8660d8b6b0c9615e43c8872117122a9c540816f18992a9e2d3859d0c16311455380df00d63c2c0268c3908ee2c3c22a88d698372dac32587910b3a2fc460d860b154e3f127f1c3df11ad3f16622864b0ade15e432d86590b4e167428a8c4d18aa12bc2858fc500d63c2c02684769f8b18b42d3859d0cba018406a847706d60fac17f802f0409306e30083ab17b52a0632d84eb11ee124c2778a809577142c62a48f791f223dc03546ad8d5a03fc3d286d08eb3)) (q (ReplayFast.packedGroup 6 0x11727b4c04d1ed1232632c88c89f6b01347da464d8a4a1932727c48d1c9d1f8e2e087e28b67195c2d94f9d8cb23e727c4c6571f113d962918f649e47014c79150078b9e3d2a78fc65d1e3d3c5e11e8f16844b014411243eb80a60faa1f4c05307d10f9e02983e687db014c1f6468d8cb21a32345c6590d151a2632c86888d1f19643474205807e0812270c65b09c1137e32d84de869b19741a644e58cb6139226ec65b09b9138e32d84e29d5f196c75746738cae19ca0f8c52903e10f1629383c4816b013405a40b9809a02e22adc5250ab504660278118816f013405b40b1809a02c2059c04d0165024e01d80928a7b148c29e453f8a4614fa2acc5250ab1155e29285568aab14942aa4203807e080a105c03f0415081e01f8206841300fc10443d780820f5a1a2c65d06890d1e32e8346869319741a4434b8cba0d2a770c64f1dc1150629185408cef195c33b46758cae19d2338c6570ce119be32b866e9f7301347dc4f358c9e3cd2784c64f1e113ea632d8fa88ff700fc3fd453b8b7a14ea7d9c65b1f653d8e0288f629e2301047884c7184de09ac638500189e23e4a34cc69900293ffe058807b00fa16b27fec3eb0a4e0f0431a4ff98c6a03ec7f2c5a50b46020c7a64bfd97fa0c5a72ccd9d1c620eac70a4df19cb2151c6f84fb981ae11847b4445d88ba3e3e1df83e89ed301f40594f3b84be0e0c1564ddb8a4a088c6ed4f358ca619545304f318b6a07d413b4f098ca6194455c4e459c8a0eac6dd4ef38c7a18fc5554e758056104c79d4e71882602b40414e4f8bb2101c23c4d7b893a18d26bbc32900d530662bc83290c951fee0318023040d1fd66668e7508aa39c23f1c5d9091a182a380c7290e661c023e3c25b0e3f0df438f47bb9f721eea38fc5d10d4b193c72746818d4a1c7a332c51f0f021c4c29982e90aba0c84325458b8c6e16c41d6c64f0cc9017e2928dda8037017c020853b00363cdc43f401b875a162c3b3864f0b6218dc33287b90f923cdc3e383ad0d02006c2c5876700be21b41b583730fea3942340c01b00be16cc79b86808ecf0d841aa88188d03176c7b388888b17162c1d685b30036017c7b48fff04be306432780410a7621fc31b85b10cca1ee43e487c70ece1fd416a8f350ff61f8c2c183790d011fee1a68f35024e050c3f1887906f219fc30d84ce8feb0db47b688810a4a1fd23cfc4ed1739017e16f83ad06be1e7c02f836b1819017e00d838300361e7c7b485a30b4a18c429283ad06be18e4020853b007616cc1a2834d1e6a050c0b18155089e017c45e89130ff624242db885f86f223fa3cfc3ad05be006c2d9879f06d60d7c2ed80410a763d9c42f8d77122622841b98e509aef0d7c01f8d771baa39440fa837310311c5e38b87038f4e1c0a42fc35f0c72010429d836d0fea217c1af8639007e16c46bb88ff1baa07d441a4d77807e402c41f485f9226401c41747f58bb615bc2ab829320051f6e6ea8d0305ca38c23cfc01b04be0eb41af86390bb6010429d85b31ece0b541c18345069a3cd40a1815502c6017c489882f0ff616e41bc88ff121215bc7c7405f807e017c3cf83790fb61fd40fa84eb1bcd1e7e01f883f101a07d40ec8d7a80bf16c41af8639007e010402f88ff1bb23ff40fa856f1069017e01f883f101a07d40ec8d7680370eb4020853b0b661e7c02f885f0a4a019479b887f108a21b479885b10c6e0dbc44488c90726078400d485f8f3e017c16f83ad06be0dac2cd806500ce1ffc1618fe480bf1e7c29283ad0b66017c42f4c19869e0d84779881490bf010429d8f371f8621fc4228881111216c431b837720011ffe01e803f16422e441728bdc80bf0eb41af86390f3e1494020853b0b663f0c804805f06ee217442f85b11ff1017e01f8ba3007a2ccc1728bef06be303431c852500ca005c02f8c19070a0cfc18580b116d22d4458581930ff63c243ff5009a012244a806c3df186140264338065007e019c161883f03ea401615a8b8c9aff07d441f479f875a16cc3cf8d7e9e633fec327887f108a21b42d886370ba20d547984ef3807a00fc7794d7f80ca019c79b8d7f11020b0c8014d7f9afe3cdc4228377008214ec43f86370b62400647f836110293ffe01e803f09b622226bfc0410a763cdc43f88890b6218dc4648fc306da0e4c6bf9001003535fe2eb8f9d00be00742b785550c0a118c1f3401b90da0d5400b806500be02c43f188450c9e006c033822503b2199465887bb0f7a1cbc6bf828107653c262d888fe8ccf193c3334ed584b63b526edc56f0c991e7e7ff8f09075a18e4020853b00ca019c16190030f3e2174417890906be0ddc2dc88fe8f3f16c480281f506c6147c0328067058618e4327803b007e01043328dd51bb631c46e287c104d20ad43d3816f10be1e7c6f385c90b1e10b41fd844f10993ffe2d98f092002010429d8fff122540060328f9d119206cc0f04fff85be0eb4032803f00ce16cc28f85b11ffe0b0c1b5900320113ffe032803f00ce3f0c43382c31ffd3c261d68639008214ec03280670b66400442e835f1e12244c1bb82c3105e400c803c5b911fe2422784c35f0c9e00f401f88c91f860db41c988a10ff6096c16383330e3e1f2439681d91e120ec41728d7aa0030eb431c82df00ca019c2d985b10586400c800836b200e16c428f803f201340241b1900b83ea) (ReplayFast.packedGroup 6 0xc1e18386348de70c4c31a46bb8de61aea884d0b301fd441e07480fea20b1bcc36950fd80da43f2881c6b50d8142e608090b90225440686986c2a1fb026c87e86c0a1ff03ac09881130db61b9287ec6b5011143ee09890f98dc21aca87bc07301a202ca33ecebd1dfa19f287ac6310635186630c862321e73d1c878cedb066543be208850509c943b61228206a1d7042c874c2fd0602091c10250e789d641ca872c18d023a435407586c30db6044a871ca1b06a6269a870c35d06a226ca86fc0730125437652b83551555430e1aa90c2a1b73fac29850d98c3a0cca86bc0eb02214356038809aa1a71b6c08850d189ee143a2b3c6a90ee6159a867c24b05850a2612d8288a19b078c0fb50cb813601c459a50c9965e0b9c5d050c78c7228c2862c29701aa0b0a7b8c6371ee1430e1a989ca933b0d841aa835f13394306020803b089542fe2dc8668a123197484850af85aa42ba7d8cfb1055942f606980b6a177040485cc6cd0db142de2e88f46a16b097c78f50b38d721b42858c2c706a20cd2857c38304be0d32856c127069541e616a838320f142ae31f867ea153088c18f50a786f2426a852c5b70cd1428e0788118a143186c2c184c6a13f0dd47c1507984be41e4814509d864e421284dc7d10f8642667c5867f0af6425e3088662a12b04a41b8909386aa2e22848c2d50c6942363b8876f1f961f448464ec18ba23b02847c1f50c7614ca846c37f1f1619fc2c2861d0675422e1c09086a1130d643d450878ba23e2a842c2cd05f9420e19083188f6317943d8508185ae089283fc2cd064e0bea83ec0c5011941de1c382d520ee1a2a78fc3651e3d0d1e1b28346a0f7042c17e507982c60d32335c6390b7219aa83bc5a1069a058c1a2507580e600c2812c5b7204919ae1b1866a868f0b3c1a350738efa19fa838c6b10f7141be203850ca0db1634267506b859e0bf2834c3791f09419e0a18f56a0cb050c830506386a6096419b4ee78cfe3b9c28c5061881613dc271505f8f7614623acc759091541762d886370cc514062808676a0b7098c82cc2651ef1405e2059016a0af3abc2cb8fd2a0ab1a747fac5b906c20eb2764cec9098e15f42c18ff50cc5414e1bc867ea0a33af426385830cf5413e3b784c8a09b1c3c1d6504b83d2080a824c0d70559411e1638359208141161dd83e6a08713bc80884831fff3ffc3e14faf82160b447d784b2a0830eb481fcfbd0669028e13080a3055940f66d98dad08aa32c281dcf59098d40e61e4872b00b940de2e1866ea06b13f422350338f561f2a313c76f0c4d40c603c80b09bbb0f7c6ee502f86ca0d2a816c6a90dfa0842815c22f0d5540a612f8344817301e405c4e459c8a3892813c73707914096799866aa047104424e902189ea13727c9c5c51f25407e03c8fb4a03b01e4059501b881613c426e501989d20ffc3cc501789e2405624e84dca02713a47f0501189de403e2db86629f8317147e050018b8a102c80047b789061eda805c5b709da3fa47998662a013035c05b46758a02171c33a4fff8d42145a7f6c5c70a0219ba7f4c49909da3f861ff84c69fb3076428c4fd7848a082a7e1c401098d3f061ea8ef09f63034c0354f9f8b6e13bc7b84f6b84b60cea7b3c5e30d113cb63b084b89e57035405b44758b3e11d2772c3bb07d5199631d866491df00cc4774ed58c9e3fb2765c6551fad3b063288f2c8867194c2194ebb8c9e3daa75bc64f1dc93ace0268ffe9ceb007c73a4c0b8a42302a756cc591fb135ee32d8eb29713193c7654a178ca23b023e4c6411f611a7e2e8869e8f7b197475b47b78b963ab23dac65b1af51ece32c8fc28f6319647b347af8cba285a3d4c6551da91e9e0238b888a9314842a447a580a23fa23d1c24b17811e8632a8fe08f33194c7e047958c9e3aea3c1c04f1e550cde32a83368a63147c29841f9806e07e20fdc03703f507de01b81f6879700e41e543c980720f221e6c0390799022e019808a810f00cc043408980660222046c0330119045602381148227011c0894111808e0442080c035020102660228098813b011404e409b808a026a050c0450141027e022809e84270124109421580920852108c0490421041601a8104879f00e41e74103806a040a07fc03501fd0f8e02583e287c3012c1f0467f8ca219fa2a5c5210a951dfe3de87828d631f24358473b8f4a1cea37dc7a50df51bc63d286f08d731e9435c475b8f4a1e52362c7a50d891d163d2875a8e731e943a247338f621ce237cc7b10df11b6e3d886da8d9f1ec436747058e661c123b2c77f0ec91d363bf874c8dd31dfc37447858f4e3e7a38ac7b30e291cfe3d987848e571cac39f47978e561e623aec72b0eb91d1e39587468ee71dcc3cb46fd8ee61bf2379c7730de500563db80148e6f1edc39b46e38f6e1b8a34cc7b50d311bd63da86f48c4f1ebc31346b18f52189a2c7c7a30b1d1abe3d0858e80bb1ac402e46a98d5e0172353c6a900b91a6e353805c802b1a6c00a47298e521ccc3e98f468ed30dfc09483350c4a194419b858d0c3a16147a387cb0f7a1da42674f858ca23e12199c65506650cee32a833a866b195419a43398caa0ce2331c64f0cc519ae327866a8cd3193c33444cb8ca6132a267c653099d131e32984c68993194c26444cd8ca61332299c51f0a6514d628f85349f1f014c7c7445d80a6))) (q (q (ReplayFast.packedGroup 6 0x1a547ce5289827e04ec7a652878b82101c7279285a4120354759443187fa10c2880d21501d64402157c6bf0dae026c0068110854f0abc2d082a6a5070e141a352818b8619da93fc7d31f1549f628984e0a4f71f045d28534a4f30b54814527781a6407293ac4e3034e1372939c7751d7a401a938c1f51b8149be09886e10d95479607391e4a21b046c886526d8d6a4922935c5bd0a7949a603481e0a4cf10f40495241864a4904088511187ce443c1f540f981f24442932c42b24c701b49314ee38b8a3b8a931c0bd0111498616c80faa4bf078c108525d87720fbc1e4525b80e248628e1c033019a04740c3804723861a6a92cc42b2275495e0cb9218a36f070c8db4abb80de032455d924a8d7b109c35e924aa4ab0384915525381a649460d881e0a49f10f424a524d81ce046c36780fea49703242138088a49301bc044524789ea491624e84e2a487034c0f052418e3a1b7a8f2c11b23c948fe0d381e0a47b01b405e809aa47706140f052398aea16f430351e581fe1b2c36b91e4a46f1a544645235860a18d2919c2491e1548c624e84de901b2044406806aa45f1b3c082522d89560c1a88ec04b223948ae00c802100d548a600b801f00d5489e2168088a44b038424a43bd877a0f5a3d5c7ab0f1a1532911c46307cd488602583b92071487e0909106a43b14e41eb521b850a02628c7c23d231d486622a809aa42f064c1408098a42b064c86a46ad806a1ab21f1c3b90a8e0f8a909c1bb2061484601d80d900d5483e37386b9011148362f1868ea4170d441b787a888d711ac23885aca4130a4414d85aca40f06e4851407781ba10dc03b80928d77022c35d90cc9f1f03a417281008d5315447c7421580920fcc2a386a90dfa085207ac0f50231481623783e6a40708a40f181faa40312548ffc5c1089d47f60388098a3f7071c75951f7a3ee0e845f951f9a3f22f141d58bdca3f30e9c1d48bc2a3ef0e9c1ce8bdea3eb01e47a650e5817e43928f9c327233547c602791ef80a243d28ebd1d7171e2f741738b1ca3db02fc58151eb884e032404651e985c6048c08051e7823647960738110a3c7045c7f251d58c6206bc0d4831ea3a3474461383f518812bae8ea8aeb1741478617390cca3bf03448eec0730161476e06291d980de021a876c5230a5243b227dc4fb07ad475e8eb8b2105c22c5a8ebc2e305ca2e428eac235045e2e2a8e9c039006e2e5a8e8c3f907ee307a8e6d1cd0d4d473e06280cd15bd47363668104a3970bdc8cd51c98092011457b51c780e602d25ded1c717aa08ac5de51c7847208bc5d343398f0a1c9419c51c5817a3c9a8e1c6d70221466e2918529233547062978b78a37f012c0238b44a37b029c23c51bb8c621494294822507220c628dcc5230a52092410351b788ce43da8dac499099146ce7f68f108ee71dcc35451b18a4a149c1f551af81ba182a8d6c43b07ad465601e9194a35718c4292852906320c6c1c78224a3532e8459782e517d9469e02e872b079d46960d48318a3472fb41d58bd4a3432e3c2978be0a33f2dfc5f383ab179d467606e8494a337091c103519996e62db41728b14a32f2e1c5f783ab17b1465607780751e99464e0a0813d00611d1e2f185090d1d0c4e0238313193d154e2c8859905590c4e025804919ae32f418985510aa61d1c3254313809232f402783130096335c5878ffca3230b9464a518f83ca080a8c6c2db04c60d128c5c54104923bc28c4cc7f1ba609b4709518781b6038c22551858b82460e24980d908993d5606990308be317ec2f885ac9af7013c02681d2829305247aa81491af60d327aac6331ea935ee2d5826304ca35ea8c0c499099d45c6123820aa007017c801917f047e45c28bfc5d50ade18128bec6c50dcd183e31f84990c1d40967f484ed204945ee826867a9d9312648bd460f89d63b22306c60f0b2218323e4c5210f91135e1ef8dac89a318cc26884d71d6a0d328bdc4eb0cc63ccc7e14f5589ca105c7aa51798e1e3e128bbc3c70a6145d675e8fb6a2e71a4c338517181c60b0a8b7c5690baa18128b6c249041511661ef90070f9e1d4422c516b89d63f0c8b4c76f0f8619a28b3c129216145960948d5c98170f7c60551638cb245861668634a2bf0964199515d87aa14ea82cc633226e41641a5515b881610541eb515987a20f128abc1271dad455607081e0a2a73af47a3515185a6041c17e45778b8a111c2278ef101ba15dc035514f82160c0a8a6c3271e39452e085909ca29318e41ac83aca28f05247d4514582863ea2754c5471d51450e1ea84b2a28303cc08c513f8af2006c035513d8ade0fb289dc19321f944e617281f68e8f1924186855681e703d407986348d931d1c3644451a2621a6a224c0e7020111162288597089110e622284390b5944de16d8263069544d61f783b901fe1b541e442138a8e084a899c005011144c636b86f5022208440c2827d016144be01980c90d3544b60628033008e039c356512b8b3216ac226447b8be617a42d6447588ea11ea894c04b008e350a35ec3c90e561af2893c4a70c69449608880130421448e36a80fea243127427a813909bd447e2c8859f08991b5639586d4a23b0fcc355511b859a0c5a88cc5e10446155a88bc4a90c69437e06890dea22b03fc889c6cf0d85444607b8634a21f177c2ab510d81ce03fa885c1e9040d) (ReplayFast.packedGroup 6 0x4cda9cdc365021641aa9ccc48d0bb23e8a9cbc4991f853fae2998feb20b93bb60428eeca72b0f1c07e84b2a727039c356539186d24e029c3c4ff25011da61bf8768a677194c99d4f978cba3e5a786c65b1e19495e0389256a277030489d53318b7a4cc29b8c63f26e1153631e854ca65b170499641458b4a0512847c5b5211d1ef627c836702864e1c3de44518092114222dc5b5211e07d422d538f8b82181a9c6c1210d590a2687e8288a7171234239429385264cf2993c5c3264d4e2634083329dff02bc77f4431890610c29c3c5970ced4e163bb8516a173039c85c538384b60cca81fc355207e199a9c0c4ff26994dfe1a882e887770eec1eb537d8bb211da998c5d526614dee27584ef13714de630484470aba45da9bbc4f524614dd61eb84b2a59b167c2274413a1be38a420984788ed31da476d92cca6e7176c15553718b9e3d1a4fec5d10b9e27f29b7c08f026a05fa9b6c08f081a11329b5c09719994da695b904c829b17640a652db8b824b6a79cc5210b9a3ce29b3c04f009a072296dc0410076113a3b1d2db0ec5138609c84e0a6cb3c5c18d4ff19fe23cc2879c37d0ba2096c879536386d219da9b0cefd0f01174e20085d28d1b1a2c34685e30a193cb679687cc9de316f4778535f843e0c5a9aec63325fa105427252d3a5a24b4c26e535b8282105c27252ff8a424bfa2a6c5c90a991c7e1ad82590b721c7a841c10d21054d2e9a582fea57f0d6495f5071858e41c48a4535986f6422219cc52106714bf616b92fc9daf0dcc76b44e1882213829abc5bf0d2619ba270c50509c14d5601f803d06014d4e77e915ea6a30ddc85b534f8b923b129a6c5bf0ced4d2e10081ff04494d2605782a6a68f17642468608a68b0d9c7c85343815e393a9a0c143215d16261ae8a168b0316242c0533f86ca49e295fd2bf0f513e5e2ed8f96a50704dc941533d847e0b0a99dc52108024bfa0a6d2870fc5052e0a6814b1e990d1e0a18346a673140c7b3533782863ad299ac3930d154cce1c988c8a2cf0dc48b353318ad2182295cc50702724ae2997c5c1091a4bb2814c2cf06ca40a26d0cccb1a6e06346d0532d891a101c225530381ce046c981532b821a12f2994c1d502f540a61c59028a64f010401f8540872b17941ca868ea64b0184018532386e20dbc4a553218816113297ac14304be40ba777c5b91fea0ad412a92f50f8118ae2de86091dde14f20a3c62b0c5e4a3a0a2c2d5070a3d440a38c59028a3d3298fc137068d4c764df82b513f14c6e7fa8fbd22bd188e77e8622a633168c31a53178bbe155298ac2cd064e453496c82fe8c4716243118332a6273c5c17f47378e6e1d5a988c03b007a05ea817c2cf205d4c3e0c98cde8ba7174c3c2530d80a2014c2ad46fb84221bec36e530b824e42ba984cee508e54c1e0f2831aa60b07941125303a176044296ec0e902011abe320852108020f7c96e86aea5e7148497952d785ae4b5a980c21f223542a61c790a8a5ff172c3cd52fd85b200c297dc4cd0b1a0cda97cc223063514062e38500a5ef0c2415652f58e0609e2979c6410f594bc61068321062d4bbe0948eca872317941c8868ea5db101c22652eb81f2053a974c35313a142d64b1835312790e261c490b4a5cf165c3044f0d8b823c32714c0db01253826699818d198d33066c88cc11a5936367148e0907523632358c6b10f014b962b58556a4f30e0c93c527186ba49c2971c47f08890746027804d03a13e667cc85ab09c14b861548fb505614b7e01580b2a5bb1d94260518b8a82462c10152db9f92153281dcf4b093240ec3e552d981da046296bc25d043e07c2299c5b10c6e14ca96ad2d12326137c27084a525a7105c01852d18946105426e433984b6173432a8338a59f0d7415a82551e614aee3dc858525754b360948f8b0cfe16142c1861b1d954b2e770870f21154b2638287c4a09b41347a35089a2923ef4844515f858e0d5c8af47ab8a421eaa950c5250c693b163288ec4a4430fbc9105241823e490235dc2290d75085611782149ffb014c7fe443387fe10ca92cc0bd254144060c99100a4af030c92b51c381d6470a90bc0c324b144ee0389216a25b02f489d4619823a44b222cc5cf08b116062c086189503013c5404f8f82463e3a92dc0c324b54866061921887c70fdc1f151e1845247828fbc32123ed4b1e09080fea1fb02f487e4213845e084a89cc233227140262339008a54b0924952450186d21402866c2292199446e193911a8f93172c3e4516f8b7a45ba962c24504091e9e08d87a68a9318f42a447a5847e1e92189c0450625471e06891c68e8f0e4c3a352c38b8e14022d9c5950b653c5e01f8f16a583179c05782b09d8b14847628f6c99830634660529985a64a6295fcfcb0f8a199a95ec1df00d54aee77e8332a573102c27b84e0a56f15ec2bf90f2a56b092c03552b3848a080a958c46307d940260e19008a55f3bc410241f9845e14bc0f181f8a55b035c23381bd20394aae2ec86092553165c23c52a78bce11da952c539040d002e01c87330d56002c1e4503181aa40c2951c5a10b5611f2950c42d21f944f6231913ca53f06248fe529d8082037421e806b004a0f5a94dc6cf220d0206040807f0b59499e06e9266a5330b44018529781ba060a94ac02f04094a4e233929181ae1252947c5d9080e4a362e085aca517)) (q (ReplayFast.packedGroup 6 0x19bc32186911f82156445988910f120ff422c4dad9b5a145a7e9c4831f4745744484dad8eee1dd47ac8ebd272e401c44f88b30d223f4a605d043112245742834531916617743c445078a0e22ac34b85071156114c03085311fda1252283c5071146014402f93b10f11141e45185b10c6e0184029804d009e17743c4869511320f7c66b8d451d92227c28387eb031a07846d645319146302c455805100be1e249d886950c6e410c4488fa30b821574298878d0f922262298c5b10c6e1dfc34e853120ba0f1c27384eb088e102c44f53b18c6e114c4598fb720861f2c448869d20ba139c275889f2762144a605d3e911661a4c2ee87890b7e4d5c2eb86050aba172c2798899113e126460553e98d2e19e4229850b0b7e3f4a2eec5dd261936be0c68da908aa36ba22fc5d90b2e117c30253e78ade1552919c03f24653f1e12a8fc684eb09d4043442f885e108c3c253e587520e8c72853e38f963b649f0c37322bd1a069058681259d4f7e1be93dd8ba21a92762c5c904b216ec762500f89da403a26ec49d09ea13729edc5e308f94c6630b83ac9e7f190479f44e58cb64c642724c4d9f66196c2718415082e3132878c3690ce5188e32a83ad0f821ee43118a6c9ebf147c2d88f5f0b151a9635293db0c2e43c29edcf470c221a929ecc76f0fa21dc47e58fee877f156c1df83e6a7af16f48c551538492081216dc2db04c60d327d5c5d11f563dfc396861122a54f5669a818d19914f4e1e984b28997132c26485830c363d1a9e8c26d15953cfe2e58f3e98db07d463653cf80ea00c27b8c5b11ee14f3612c93c986a60cca394c6250c360df43948f6aa6d3189430d861506aa4aee1b992b7a56e4da495d83aca37b00fc01e82fe891f123c8de53c79f7a4e0a9c5c40727153e8e2eb8fa2a5c716c427792e2a7830d6c3d08fbd0b153dfe7fa8f7f1f554ede1a79278a5f34be41cb53a59c3614bc6e253a181aa0a5499e5277834649da975c27b018e09da299c2330a65456e8ad851b0196031413c515b819e032413c50d986aa293a828cf8d20a142ee2e785d113c93dde9cc932f0fc6036c7bb509fa232280a829c3550b153fbe1b98e469dcf1744768c3771f151c3e3878f8a9d5f1dbc84d4e479f1619fc2c290d894db096c2e94a6b8272418252fce471b99295e073811b21751d8e3b184c094a3076484f4a498bb63c3250cc5c11f2d27b62e089ba936310049e049618aea1832453c5d727911dce3b98564914b07641bc8ee689bb104428184dc8f1327b452f84f5093a1e244528a6b0c7218dc50c8a65021612cc4d883d50b720d8452484ef20a619a2452c78913da297c27a849d1d5e22945248501278e28641ea863b14c922964f68a5f09ea127475784e3024e22943c486110c2a4e844b081d9114e29442818a5714da0de433f87cd0fa21d8435086e9097214740ce847f012a17647f748a7a74225840ec84830a3a229c9d34eaf93da4edc52f48a593da297c27a849d20363abc9688ed1149212cc452915aa5c7120c97547898f1229249de8a6b09de4044829c7c30d424e847ec89609e871a5c81b48a7a742414c4b048a593da297c27a9037274225840ec88a508224b8a452c9ed14be13d481b849d114a229c27191930a46190c3da81e91e854b8e52884830a3a414e3ba8ebd20d2414a768c4f524623abc0ad85971fb51e269d0896103b227b452f84f51f52102c97183d514ca4e9453585c7258614040af8a19136211342da847f1da214743508788a74b229c4f68a5f1f52229409e81411e9a13d424e865b274a28647d78634a74b0f5453285b106be162c3e08ba527494b8e4f68a5f08163ea49d0896103b213d424e89b1278e29ac7fa87c30d4212cc0ac92e30a394f1e2e392c3096605c422749eda78e29b44f68a49274225841bc93cb277a29aa9e5c4e91e92426c33f876f0c36404a9e3c69513da292445288a70bae4f2453293c714d616fc4f68a49114e22942eb93c914ca4f1c7698a6aa79316f42ba92390c0a3f3c32553c78c6e402c52b52eb8c6e198c3dd851a8103020497549ed93da13ac9d78a6aa0a71a4c53649eda0a61a544f653a59da226c2829d05314da294420085cf2076295a829c40714da27b49d0896103b213f42618a570a1e18fc6da90530f961f4434e86a1278e146c535847f0b8e4e949614c4da5fa18d24f6c4fd274225842618c4b189a3a9c4f68a6d0a220de42e084071cf60e5c2f385ad051e1f8a4f6cfed13da29aa7c1d0b3221927b69d0896103b21a343d8836d13da3e0c4d853c7a0ba29943218fc0a78b11546a54ed1878e0f547688a64a78733940c68d52a783173c81d4eff88223bfa9dfc50725154e869d093bd8b7e1a5c76953b38b7e4eca9ddc5091ecd4ee634893a6a76f165c9d9c6971fa54ebe34b8feca74329ac9d793b30f724e829d9d3b314924eac5368a571f1a3af480c900714be29449dac49d21dd4ece53593af275629b452b93ad14be183c77d863714a240d453253b1893a04e477553af89de13ac5248a5f275b04e47d450ef827243ba9d5c695266540d62de840707aa123481a53a989d641729d3c5bf1da54e960b5844ca7471a7433453a18f2a26c29cfc47308ee02bc28751258db61be4892539d80da026299bc041009a035495a4e37874638da3dec4071f4d189e32990190932189a27cc7bd09f2) (ReplayFast.packedGroup 6 0x2454256940da34247049fbc3ab171a14bc5e44f29824a08ec51e888b064a07742af8f28922b1574802864b0ee6180c48a93ec887b10f41eb53af8c5e12ca48ad0050ee647c4317836b0966148c293804107ae10f4944817a8ee7248c3bc855d200a47c42cd85a30c62148c2c985270c12506c8d893eb0ee6010425883d7095a0bfc226808501b601ac15f823f062e244448a90c11352475c8cc836b254f07640a2893ea3a730bc28a8c2ca18318dc0fa89e1157b0d84777491597362e7428a8b6c8ee7166c2c9855d0c1247c42d186310a4a14a43b9823f044a0b049f7806b254e46f444490c1107e23840fa88cf09062e6a3b9d1a10aba4744a0d8631062e1dcc488c0df27d11dce11d91d3238204944888049122a2e6c5cc80cd0a8e1dca48ac52f03c6307c60e80cd042924465c5852f17611de6491900523e2148c2ae8abd122a24442cd86310b261de430482b313b20d843ca87c50e624ebc1fc93f7062e0db41d983af019a076c11d8566a7ef148c2928529047e282c1608224a75f15745f28c3b047612b48e88bff02de2df40ee905583b6159a3bcc923200a148c489847f20aa0514534835523e22af43bc8516957b148c489940c8ef3148c3bc87770ec23b6434e8aa9157a199c80884eb15164eb455a4abd8a4a148c55e86411226051453486310c2a185c25e810d06320db41c793831419415623f8523200a149455e891323e2248c9fb90550c2a184431c8a3b275e2aa41a7851d0ef21ddc3b0869d09720f7c54e848d1516507e2db941d89de19a282ac52327ee11fc291851d20aa1dda802c55d0b26166c80294198c8e181a9fac1091fc94f6e27393f92815415682a89d8a00b0acc19089230b260c9c92a90050c8e006a92ac6310a46223448b8c5906be0db461ccc390b1540162ae86471e413f3e7fa92c9259d3f36944834a9e43166c2c98fcf0c09248e2ae859b0b2624a449289230c0a181c493cc191f99248e2ae8523157e149456085610abe2494494859b0b46169431885931e4228fc19393af28321824a0e82ff124e3d3492a892303b2265480281351e2e05dc18b831b0382020a92ac5a30b4a4fd40b581550105249e51f83270c620bfc493892301c249540f0823d022e0c6a493c52303b2265408b93da9247249c4918b7116e62c5409183250e363c9c15d89dca83b059c2cd85930aba18240ba9004a83324a44928f21147e4ebc193863127d60bfca0d80ed02e25062a0dc6310a4a14a418c87a521e950667908a3f125224949d783270c624fac17f815b1fca4fbc1b293a1062e0c6ca0ac1c1072d47068e08b6ca75f0c9c31885230a520bec962863105fa4fb49fa915123ef05940a88fe49e43148c2ae82df1e4247dc8cd940f13ba0d745c851f7a75e0b7c87686310a4a14a4a0c941514de0d445ee8b7503b247dc60289950f4a2ff2a0cc2df21da24942918fd1028a29bca07835117214ebe49289290a462afc2cd85930c124fb49fa80e100d607849d78145141e29bc34089dca01b4fa418d4f218a460b7c294864704123c82313c6410c4d40162928ac1124a24a429393f9233e2ae42748a91091a0fac5578a9f0a164032790cf2105be40141b5541789d22ae2802c9250a4605141c19415281e27745078fd120093c8616f85a50c62148c18b8f2106d60d340aa9415924a148c0a28995281e07645b65413869a0daaa08c3571721503e55f81f513b9503627384eb27f22ad22a5c6410a95502e27584ef150d4fe6294852727f150260e18118a80f034403542e9858e0d6417454058b2605ac0b68676a80707d45d0540182da111a9ffcba317b209b457453fd84863d8a9fdc62f0c6218a40d581a51ff14fe68c98fb2a7ef07644c753f581a6469631881e1035e46929f9d1ab03c14fc60ad810902e23f929f7c631052e0a5418b53eda3f22dd45b983a516e14fae2918529258946ae2cd85a5071e46ac0d482ac8d5f126435753e9835607829c4c259058e0eac1d093891e614f6e78b90f4a763148c29491528e2f0b1c31d825903ea3cc438b82e8a58f2e742978c20a3eb00349634fb181e247d25efc59b0b4a3ec47b14bc797be2f1c1d58b76a75f166c2d2821905553cee2ed8f3a8a9b3edc3c7854ca70b387c6f0826d19154aa62c892a8a4e70d5433451758af201aa82bce9b19be11547494dad9d423a6422a8ce49817212c04b87ea8bc7178c45583fd113236b4448869700a6013c6a98e9920ae12d444f901309d23e343ba8c0a9b5b178c9d788aa9817014c02685171d9a11fc23a88948bc7178c44f8c0b11660ff444c9017112213bc8218895082236b2821d2731d99302e1fe928a96d710449ed45e396d6224427583fd00a60134821889508ea101c23f847d0a2e178c2ef8775181622ca821c4eb07fa100494588b30b9e40ec44c500f89063e8a7d6c47f1f4713ac7d6938487fb0ff444a93bd11563e8c44f850711222dae5b587b91f1a3fa444c4fd39f6e1e225b5c5b709d62dac3344fad9eb21a748098615201d3e8e9de88ab07fa225420885031166141c6d6c05300a2013444884ef0bb211dc23f851700be1dd4605d1750f1114c634b866e8a0f1764029804d080e3eb21fec50707fa22ac60586150c223f4c44c8dad0a2e1de43ba87611d7a12e480383df0a6136b62778fa287fb141c02980510b8622647e98dad09ce)))) (q (q (q (ReplayFast.packedGroup 6 0x43aa083c787125204ec083859b0b2614d43228a3b01b646ba29ac787020e0c9c51f91f3027614d42cd859312224324604879f283124463c38107064e28fc494813b0a6a46540b885a50c6230241a5835114dd1e1e09d81070f0e166c2c99419064e00ec19082b301b649546bb479f81b6057c1b590af219d1e1e32481068ecf2b545fb842717fd04ee29a8107027647cc193878706d627744ce87668f0f0dac48a83610ecf30243228c0c8277041c2d286310ece019403091f302764a241a5834d06161e1c9ff8107064e47cc29a85230c8a248c5d0826d17a91e1e03080650c5e18c431480d51fca04247fc47678ece04ec08390cf0a6a148c8f983270f0e219c4358a0d13c245d4a014787820e0ca42918a0b020e0c9c29a85930f0e0ad44468a3b17a904ee41f92a702751d9e3188383215e31643b386310706316485781070b46169429190791e3e050c94492db2336222449289131206233c0fa879e8277041c29a863102760e0c857927918b224440aa81070a6a164c5c28a3b8c8a44fa488c59b0b260b0479d80d301ae2e14322860a8ee70384305474995962dc41368b6c82771dcc08385a50c6224443a4834b027604fc51d8a3d219e2b2c5ba826f16e128f609d813f03c228ee294852700ca4c92488c1070b4a18c44888155069a3d4418581e100ca018451d4911820e14d45c28645170d1dce08385350b36169431885931222210c41f8773028a0d3449f830b14762e1459b8b53032619148ba8af301ae03543054a3b8c5e18c4314816724863fe2488c6310b4a0d2c3b9c8430ecf20fc94441078a4614d43b98767020e4fb431891f116ae0bfc488808502be248c01d817727f22ea2491c34f06d642bc4918a3b157e1e1c5074a3b9dc218e43e08eef174a423c5064923947628fc4f086371ddd24463b986310a6a47c43b3810716ae0bfc9f6834f0a4614941b58bcb12462bc45b88b8d16360e841728bc7147628f451f8385067e0e0c2c58955122227843e081890b9a3cbc7e34bcb8c620bfc41f89a9028a46640ec893e96af4fb401e817502e24fe45ab8ba9a7ea27725abd19f232e168c291859312462bc45ea8b8d15a217f42268bcd08562a2c0fa810b14492bc61d593d116d9247e59a8af1031a2d4a488cb5516ae09b456441078ece14d40838911170a17fc5c34911923e0e9c5f685ff17dd041ea0d877323e218c4488836b237a0bfc0ad810702e23f949f793a1282a0c5a50ec23f1ec52446488879d28361d9c3b991f10a6a166c2d185a50c621494294852706ca28741a68f510f4a2ea416190c50176036c07191c91fca0394076817b07d611dc27a851117d22e7c5958b81187a30c4092823307e21ab25d4c24d25b22e148d481d912a928768f88631067e4a2418b8065267924468f8862f215e41e40ad9289008212ca3b3c7730a4a14a43b38911047e089450e8ba902aa42ba5d4c63106d6059c17f4a1d8ece2444a0d83150ee614d42d2863105f63b7c48a899d123f30242ff8c0c922b148c4ee891f147d24463188767062e2444a0d47ff933a1de64ee835314dd1d9e29a877317521ffc292852917961d9c2bc87788fff24545ea476797522f2c8f8876703c201a40328bde8ecf2ea45e587730b4a18c417d91f106da0c5450e834b072e0a845f1892511121d9c3ff4be3a34218c417d862f0c52475c07d8ff9135228fc7a6808f02da0d849ed8c00943b18c417d8523024e05448eb89a91476222451f93c1251228725e5d1f10b3616943188317063606ac9f4806501a60aac7e6839697531dcc5d485a50c622f2c0b3815505fe504a5e5c63102ce0bfc1b59421070649a47b14ba99752166c3188593062e0c6c0d581e101c22f0e3218608975347c42cd85930c16181c5c7c0e1227d248e5e18b8f04da2b4a48fca6f281e504248ac63105f62fb45d08c0905c209ac4d44779a35608923b9c7730b36164c9d893eb0c111dce48f85350ef21dcc325860323451de65c287738c0217f48cb45358aba248c802864b0ef21dcc23f8603122a14d448f8b7316e20e942c587c3174f1a8428e491f807e47c431880e100d608f43cbd00d062d14d62918529041207cc2ae864b0c0618dc2d886311afe0bf41a7858b0f822e9429a803907ee148c2928529040a3c5c11391b1174e247c2b2879703ba076c02e4ba797520eac5e58547174d2ea65d4854717c535fe0ea82f927d924562ae90050ee6192c30187790c62245483f82ff02ce12c4a0649158aba401432587730c0624547948d7f01c24fca794c21904a135fe3bc855d200a192c3b9860327da24548f8836b215e4a248fc8d7f111124562ae90050ee6192c3018779124624548d285a30c5e4fb40ad817509c64fd48fc8f2921814fd64e984eb233d3ca6019852504da07d45e18f2916e147e65c78b8d07562db28d2c03d23e203848d28151234305949fa4915a00a1dcc49187790c6e169448a81d501c20784a1091d70e9227844d48a1d06de3dfa48ac55d200a192c3b98603122a02143bc8631284647e49fb836b1ec60c5c19f91a0a8472dc45b6919904da26a29fbc55d200a192c3b9860300ce02143bc91f123f20dac94491a182f612b49fb91a0922b2454802877312461de431b85a501c20784a1091d70e9227844d4899d1ddd50862d281551ea20daa48ac55d200a192c3b986030ef2) (ReplayFast.packedGroup 6 0x270625684fa8277169431885230a52054c0b6940502d605941a58c01165243a42918529041226845ce40758b460f642cd809508fe11dc00385a50c62148c29484e700ea04ec27d8153280a05ac0b2834b16b22c4c875820916aa26861738a1314560d6c4d0453582123c7a09dcb530276139c23f84fb8b46148c2c985270a6904ee27385a30b36025423f84770082164c294852701e2057c59b86770276237c8d19193026625e40cc8b8116ee2c8c5c3413b8b46166c04a847f08ee14a42938b8709f6464c275813a89f7168c2cd809508ee149402888db0c862bc209dc15f16ea235494490d880eb139c2d183d90b36025423f8477008218bc2c985290a4e049c03884e3027613bc2758a7311aa11349b6803101ca13ec0b58adb00ea486227dc9c10a462a542d286310a520d2c8758a4f144e08241ad8c2a8277139c31785a3024e138c1ec859b012a11fc23b85230b2614a457f8a95152e04ec33b89c1144e08240fa8b6d02d613ea57fc4e70c5e168c09384e307e2030c274848b00e2049c2d183d90b36025423f847701861d543ab86bf0d6a496c92b8089030a04a456d8aff15b22b8c5748b238d0a144257fc5a50c6205aca02834b14a52b6e0c2850d170123fe2d8863711fd10f6291852708791e5e61e8455186103c602780f1234503be881808680eb45f40984013a6f626f2003cc23000e2c8c31880ef25b22d0c03a831f0f2e004c8d0850e8f2f46c460e80751762001c59180ef25b243d42928649184e151c5a1804d00c2200c57f818d03c22de21fec8fd09d6246a03ac007164603bc96c8b43184601441fe8013800e2c8c01e85290a4e4fe48c9816916b62de403a801287fb4b642cd850f07fa0c24323868a87fb18c418c91bb0d0a090c32540ef9846001c591803d0b461694077804f01da06b490381c503863d345bc8c11010605c41ce8bf681df2d0c07783fd16b503be6118007164600f431880ef026a06fc62c8f4c87fb308c0038b23007a169431881270f2e05940b381b103662fdc1a58c11065e04241fe8fe48f2f001c5918b790f2e05c456d8bf6972f013483a4adb874e30a43238be08f2f06145bc8013184204740758adb00de031408886d90d6a1b8c04484e90261004e08e80eb000e2c8c0ba817317ee2b6c00991db21a61ada03ac0071646061c0c68b5b00ea2bfa3c3c0ed1e991bb62d185931f4d07de076940880eb01345f1401384e209bc8cc4007800e47dc5f0823704664662003d13b183e47dc5f08123000e2d0c07380750202004c067941b179101d68fb8be10a4614a416f91f88027011c60f91f717c2048c01a85250a4e1b4479383f107d63072003d13b183e47dc5f08123006a013c860900d0da21e5c0038aff008a1a9c35a86ed00ea2e5c1728f8f02022d6c072801303ee468c56d926304e21e1c8d28bf6a34714a4293803b279d01d689d8c1f0f2e00d486091f717c2048c0038aff008a1a9c35a900d0da2013c07e86310a52149c01f92a705be0bf408080e501d200c45ad807515b646ac9314007a01a1b4402791f717c2048c2918529000e2e5c01f8fb116b603a408082df0411001e80686d123462f2489d8c1f0f2e430402791f717c2048c01a82e51f1e04045ad800700263ec4353803b0dda2b6c13681f6a34747dc5f093eb172e3e3c5ad81b527de40c23cbd1f717c202ec06780c3019203345e48aff15b62de43cb807303522ec414a80b0a01b44ec80691a2a38308fc14a8f62a34700d489d8c1f218247dc5f081231e4e011457f804b183a149429383e908de308a860c3f1218144ee8fb8be1024603f431891a316b603a48e082df05fe04049f586cb17921afc9098aff0a460eac1cf8b79182203849f48b4322763c5c5d85213a3ee03f431891c105fe4fac5e48be101ae0eac1cf8b79122a30428e0d1f717c2484c8e08b78a42747dc0709213283607840d68c22a4274a9c5cb91a316b603a48fb8be10246484c08086d10d722f2493d8adb04da495293dcbc923ee2f840b5927aa54f148c2948208a4f70e945fb525580de031c0435213a3ee2f84291852923f30b941048b96a34747e48d18b78a3f347dc5f091c1875647028fbc647185147ce0368086a34703f431791a2a3930a5c90951c19792180c61451bd82da12ca8d7c2e7020146b62d1859302ee111c86f51ab8f0e46960b18c20a01b307c06180c9019a2bfc56d900d16f1468e0ab84b2a3431a14614519b835207828cccb9727d62f22866c049045e1a9a3cbc20d01be0c843188796a19319bc0b78670a18346c460e500d8b46164ca0090dea00b09c48664211845a08427e6c1351e993d4631d863913ad3cee05f80cb15f13c7e01e91f69dbf00f49f84c37986e061c0c48aee967b2cf40768b1a9aff013402882b0971f166c2c98b8f0c1530de59b819315e52f8e01e85290a4e01e4077803097bf13f424a4bcb8c62148c29492c505f52f1e59d8b4f0a8e2d125dfcb8116562b8c30c8b4a97532d5c6164af195e22dea5d0c5230a4e46b25abcc410a8e2ed2578cb6f0a8e2e1251dca3b18ad28f62d8863724f6417251dcbbf0a8e30da506cc57185214bc5d149e1a3822e12491c5a50c623f3248ac1af03c12446382827a8f3f423c9b0915e820f4ef4083478795b610ac60f44fb8b46148c2c9852709f614d622683d6827718c4291852906d2)) (q (ReplayFast.packedGroup 6 0x11448838b5288a347045b780d5009a14a429380791f6200c459b80e508a104ce58a81330246191c5b94133809a149c294804100e600c40728b1516fa2e140d08b6d046a18c451480cf16e247045b781e3026609f45398fb10f5e2a0408086cb0dea084c5094a81962a2db416f82e716ea1a5c1b54a7396da47045b781e301ca01cc0688b150c5e18c459b80fb02be44c45ba86cb235d04ce02685270a520104039803101a218bc31891c7016229cc09980fa94e7166c2d1852503864c22514cb8503422db411a8b7d07f228a402685270a520104039803101ca1ab458a4a298096284e8d88b7a83432e140d093eb149d0be602680410b46148c2c98527095a0f5ca03844c8343013402080d70342091c03541a18a4a27ec5bd83f3087a2b2c01985230a522dcc0d093eb04123c5c5b882df16de031c1378b7505f22c5409181050d9a43320d0cb73047614944fd8b7b07e6012c291852707ae106421e8acb09622c549f5812316e2031c477408d80ea06845c3408b89622c54291852707ae1064565804114261b4435c86f1011a022c063800f16e244e450ed33716e5284e58a804d221a2cdc7d8817a93830be48dc44fb87ae168c2c99182855314a4293804d00e627020d0c0070082149425691b303420aa477284fa93f7119479142a983420aa24e0c0310c5e18c40d481a301f50aa62c984ad1e22168c22680d90b3614944fd82a8834312b4788859b0b46164c29289c10342113406c89fb9dca11dc92884729383192407091b30b2647c489f49a183524b623cbcaef23ca2bb227dc0e10b36168c31785930c0e078493a83fd256a192a1fec525009a01445808b09160a2bdc2a383fc8553164c2568f110b4611343258b0b01b20104787859b0b4a4cdc87b91c7035e0aa20d0c593095a3c442d1844d01b2010427d9175009a2c1a04fc4f51f6501d60038075013e001c0d08a290a4a114c79187970082168c29185930a4e12b41eb844d02a618bc31884530b46138c4e080fb0b26113406c85290a4e4db401881e10c6206cc62c44fb8c5e164c291852707ae168c256844d02a6138c06c850b09f607820d0c007134206840708453087a149479189fb00c6148c294820501c20784028863123de19245758a1303660c7a509c04516962b8c6188b2b189e02f41f986c693f718bc04a80410c6218a409d8ff88343038421e8ba113f606840f049fb8a46149c1eb841908a601042d1862f09c6270457192630d661afc37080bd00da114c4e08095009e3f94072928b020e07840c293fb273a2d8c60a837d025d27060d6850c934312c400344fb836648da04fc52508a63c8c5bd845516fa2e04291852707ae106421e8acb24c61adc3678ba109622c540bd910d240e2cda03ac00700ea027c5bd85251dc9027e00385230a4e027c21e83d7083246c450e8adc82770784099c1331f99027e8d88007013e02542d1859b08ee148c2d286310a52284c51484fb164a454c0a9816b280a2e647838bfb0696268204fc09f012a166c2d1862f236211dc61a89c102da3c4420c815309c62d741fc80c309161d5435f90d5030a1434618409f8a4a3b94616409d8da21ae49314075800e01d409d809f013a27ec514c16502d213ea4fdc09f013a168c1ec859b012a11dc2d28525164e29cc6098a2915022ea45da82b1050a27ea540c30d168e06648f24a299826168c1ec859b012a11dc5f28a29073e2f32514cbe5164e0104318852527d62e6c17f82e5145221d45ab823f178129ce59385a30b36025423b86310a4a14a452787a5175229cc5f293eb17360bfc1728a2894e7149446d80410f45293e2cd85930c11027604e85230a4e0f5c20c8a1da1fa06148aa409d887a011457383f3143a2b440608239013a293c0d09154949f10f45638151158a1b1e08d9392813b030421e80411592027456392150d861b3c54a409d959201c411c80c107e603840228095009e2a047f280e501da2b14356812315a63c3c1238acf159a0a040f1809d04261bf43634a1d887a02540208a73159201c45138a1d00ae026c36186cf152a2b1c0278fe50f4603b456981231589287621e8a4f04fa2874567828515b22b8c56dc1b31fa129ce21e9155034e2b8a527c43d012a01045648a2700e2028436186cf152a2b1c0278fe501ca03b407f8ac4944f03840cb819315b24fa4563409f87b2027c05e80c1149e10f43008ad0813f148c29383d708320f6451386b70d86498c52780e1087a18045688a732476027a539c27d05024ff45674a4f812a29ca513c5230a4e0f5c20c83d9012a166c2d18a27030a43f4527843d0bfa2ba254ad10d09622b12513c6cf0a460f6404a8529144e0034036807114e610f4564815102aa2b14324810322a6475a513c09507b2289c291852707ae106404e86c10d6a02248aa8a738b36168c527c47715be169431885230a52054ca02816b02ca454c1a5830117fe2c9c4d08b9a944f148c29383d704fa4ff48aa8bb505022f341268a130b46164c22680d9058504ee291852716fa10f41eb8acb083200cc03680bd01121adc35986bf013a09f409d93fd16de0a043008b7082771b3c0228b8507e612c458a910d166e04ec5b9812304761aaa09dc30d16de0a141858b7680eb001c03a813b095a2dfa509c5230a4e13f41eb413b80ea001c2d183d90b36025423f84770276) (ReplayFast.packedGroup 6 0x1d4086808b179e05840b980fa8117287479d804d09ce00ec0398f4d000e0f1c3178109096501d6026803b00e63d3400383c70c5e2cf407e84b3087e437a003c00700ea04cc0458a1d087a17fa045c075000e12c4256808b0b263c442d1844d03ae048409984190a4614a430c82a9044e03c4589823905f21adc3678105221a0b7c32282070bfa2bac8d4830d169d08e61138239046a2c1a078c593000e12b478885a3089a04cc568823901e1186604581d7000e3c4420c80750c322c4c37cd1b115b9186600384ad0116164c78885a3089a075c20c85250c321be488686d10d72498c7728adc8df31be48d88c308df346c45a2920716b90aa603a8007095a022c37c85931e22168c22681d7024200d420c804b07b21a9c1f980f116260be435b86cf221a19142fe8b67189e481c154464598a62d449038b6885f301d400384ad1e2210640eb85930b4611340788b130266148c294926320fa0be42fe915327fd0be65b38b09255a313a078cae90bfa2b9a045c07503ae04cc00384ad087a0be48d880f123a62b4c025921f0da2191428a8bcd0116310a322c00703ae01d421e82f901e22b4c90f86d10df21b0425691b123a6012c0278121006a010461d83f114523c9c5828227280d0be6003843d00ea075c0908035026612b44fd86d105f230ec5e78b49008e312c8d891d307e23c9c11c8237189219145f342f9800e10f44fd86d100ea04cc2568515179a2d1c62180472362474c045c08b00ea075c09080350c8a310417c8b5293f7075c03a89fb0a2a44345a349fb83ae001c256910d16911be600381d700ea1b3490f84ad1e22106437c910d13f610f456980f1168e14545a44ad3800e12b403a8b5f0a2a2d824fdcac9158e481c57146f98d6a1b3456942f98266001c2cd85a50a4a14a41138bbd05f24bdc11245ff826601d406680cb1799075e8d88007095a12c403a8b29164a17fc03a8133000e12c458d81d7165e19241d58b1c83af001c258843d158a00cc03a804b02662c6c0658f110832010411c83f313f62c7453986f91632035c576926305021adc35986ab0d7e075c9ce49fb8266001c2588b1b075601d237cc3f30266001c2588b1b047210f45628075095a012c0658f110832075402086f915da013454d8247162e09b4477817b023a3ec458846f9800e12c40208f0f1632151c562813316363c4420c859b0b4a149404a926305020aac35b88610df201ac109824703c62c5a30cc0070a4a2bbc4fd861916b92bbe8d88b008c3314944fd92ad186104ce0038593095a12c478885a302661134300807503aa01042928619009a27ec8e093eb15d62bec9568fb1189e30c41f98bbe8c332bbc30c8afa9627031490f90b324912bee00384ad096204cc994807495df164c00384ad1e22168c099844d0c06314a30ccb13000e164c2568f110b4604cc226860101c601d402091b1240e2c8c5618b0916022bbc1f98619047608bc57d8f0f15ed2c8e58980070b2612b478885a30266113420c8b23164e498c35b86cf221a180c5a84b27a3ca2b1a591c075017e048401a80070b2612b478885a30266113430084190a4a14a40c68191158e0aa45a78b4124c61e9435a90cd16752c4e2c98007095a12c478885a3026611343018b328267001c25684b100ea10f40998b290bff145459341338266057c003843d095a01d458985ff0a2a2c145b0921f23621b2c8e986bf145117fe03a8007087a2c4c09d81210266057c2948523258a12b45cd8b0316be011462191b10bfe474c620823507e62a02589c0750242036c003843d095a0104026807323823d3407291b100d6284c8e98227049a2d0c35683f107e63102099c0db0a52148c9628007087a01045898133266e4ad42d1859b00a611dc0288043009e01d409d8121000e12c43188301095a14948e98b2317362ffc5818b4705ce063485c888307be21d2591c007095a01d428a83f1173a2d245db82290d8d04ce03a8b130242001c25885290a464b1409984ad23ae04143688b43164614545ce8be7046646c4617804b16ab0fc47934b2380ea001c21e8b2296a70fcc7934b4383ba01d2591cbe5074e2ffa589c075000e12c421e8b27095a14545944b078a4614a41028b8c95ff03548e44af1a4da1a9a569d1f501112a56509830d237d2a0607486ac94e7166c2d285250a5209041128f0f0612038c8244787809e1e1a514c18924b5287606580c515a1284e0258049176513ee1138f6315d504ee06691ec826700d401b8b16813f166c2d191c7016202360e3847281170eac5f24075800e0234045813300ea027c09d43fda3aa078209dc0d302760782154cb4f07e62d1209dc04d0082034c035822709623c442d185930a4a06a40d882a9089a27ec8df860318622d2c6278b2b15c62f441f980c70d8d027e256800680eb04cc0458075000e12b404f83fd15da07840c2813b009e4794577413b87fa0784020862f0c6218a409d84fb02d6478c7fc44fb9e22010431786310302023c7a680fb035a2c1a04fc169013d0ff6291852709f5027e2c9816702a2027c33b8535034346c41fe41338c860232045c007011a01d457986430266180c21e8ba103422db43a4808a88a30dcc3c4413389622e145be83f9162a04cc56580c9149e11440918a1c88a306845b691c116de078c0248b85046a00dc02086a70d9a))) (q (q (ReplayFast.packedGroup 6 0x13a479b88890932194c083883f0a76376c3358913123a249431d92f30cae1a5c2df82c5224e19ba00ec2431e6e222402088f30076007401f8ee3122620fc9968ddb03ea23841f3850b1bba24721e7c51f18350e561378dc2872316f42a0434989e612ca17cc4ef27450aa624c916a854b064c68e429f8c6612ca121c6950f610896020803d0ea5084e05792a32581081e45093271151075e2d885b9105d03be03680bd01de4e7209dc51f0f361bfc7984133a11e0d5c7f8410186d203c207dc70122bd03c6166935481cb01440278633063d02d6028804d0b56167c158407d80fa170403e91290b7a03940788d490092349c03e85bd1e2e348c05a8c63084e208445f826d0a5e34a42fa8d5081e30124693807d0b7a3c5c69180b518c644a42fd85f3077634a46a88d3f04da14bc41840b581e234cc8948045193a02d48e384651a9203448ee807d0b3216440248d27169a2d2c86f84391a9a145468e81af034634e4689834927420cbc69480fb103503c68948045193a02d48e384651a9205dc0b58d4d0a2a347205ac0f1016a318a078c10101e2011464e80491a4e0a8469c82951a5209b4691918f05e60e7c69640b581e2011464e80491a4e0a8469c82951a5205ac05a40f18092349c0228c9d054234e414a80f11a5104060248d2704460e4402588410a9a20da07dc07d008a32740248d2704d609bc6918c631e2e171486f40f1873634ca072c3bb1a7d02d61d18d1c80fb011464e807d01a6347406a8d290092349c05a8309075634b205ac045193a01f40698d1d01aa34a41d18d3880fb44a40228c9d169a012469380e500fa119405a855108e218240228c9d00924e8469340b5a252012469380e5169a011464e807d169611ac0f5847108ca089411f82430c1101f605a802b00f601f478c83e881cb011464e80491a4e44a45a68b4b053e0a54152846b0b5a1aa4304911908b9027e0198045238901ce89c91051f1d016e1bc837113e10166255863480af3a1c22a8e8280ab005400383c70c5e015402b8b3702da0594259405780aa005402b816500b22df4061805a80b3005402a805702ca016402a8057002a05945b880c100b72bcc084805a80af015400383c70c5e015c0b084b280af015401d801500ae02ec00383c70c5e18c4291852901f6016c0398b1515e6039c06180c116fa2dc4962860101e22db44f08b6f00ea05dc5ba82e7020244149014075800e0f1c9d740738c5e015400383c72379016e01d85290a4e2e5a02ac05b00aa03240638bcd017a2c0c8e0801516fa02ec3188915063d016e05d8007078e168c02d8073244a13f4900407380e6015406380bd15f2119c5e8407380aa02f405d805b236201cca0d824b03c2061403a805123823c6c3cb40758c020ff45848b010a8e2bda039c60100ea001c2918525238203c4584803f00e501d630183fd161501ce484852f15e9016e02a80c7002a2dc402cc603170d015637c801515962b8c02a8ac30362005456580bb03c1015602a8007158e0f1c31780590966005456580c315be03045688ac500ae055c0b78ac915aa289c85c82df05ce43b4566405981862b7c0608ad10c022b9c00a8acb158a039c00383b900ae016c1e3862f096a12cc27381571592289c038910d226a1b2c36886e10e7604c41e6852d0865015602d80590176001c1e385a3007a2b8c02a8ac30186030456f8ad10c0203c457384af159e151c900845307c61e4c2b24055802a2b2c05d9250802b00540628073239e02fc561807523822b3c3008ae700aa2b742a3809f009a02ec0724073818a005403a91cf0c022b9c05f8ac323822b3c02a8add0a8e027c0268fb100e5027e00385230a4a00fc484852f159901ce0628015159201d49f58015018a01d405f8ac323822b3c5668007239e1804573852f00aa2b742a385230a4a01cc56c818b1316070c5714073852e40245714015819a005403a800702760f1c8d68bff017601cc1ce8c1280e701cc2928527052e0fac04f40f180a2039200ac075017e00543018b0a81cb4ad4a0d405588ca0aa200ac01502c2001c1e3804d232a4eba00ac04d007601cc7a68075238218042948523258a015405d86310a4a03c40998fb5016a09f414b87af03ae0aa400a91b7040e0e545c58b99172a041c2a38450802b039400385a30c5e18c42928b3501f62ce459d8b45178e05cc0f183b904261e2427180150ded0aa6292852707d1081e0eb807300761e1c8db8b2b000e14bc026803b00e63d34072805700b602ec049841922460f3c00341d780ea18043018c56826714a403a8523258a1804039804d00763d3407280f108a6119c2328132802b001c01c85230a4a078c2978015025a2ac2099c6310c5e139403a91c100aa02ec00380390b4a148c2928bb9173e2d8c5a58c31189e078c09983b90a5e151c1f1898b15621d0c0e08015069a04b45324133830a062c0588297182903c60788185030e43dc2338b6281e301d4039804d00763d348e080bb01e202d4229846708ca2ee40728057022201d436e87391862001c1f18601189d03f61dc83e081e301cc026803b1e9a18bc318810d01f603c40728057022103c603a829704fa05c48e085290a464b1402c86df0dfa03c41ce8b9524be2eba078cbab24be2e42045c6fb022101d606580cd0c5e18c479d8a1d179a0134039803b1e9a) (ReplayFast.packedGroup 6 0x13402783670fde07646568db5054a13a46ac88b51d72053a1b3c04d009e163c27485010a2a336c6a4818d06ce1fb2280c053009a36c465684551b550d9e28085c70802173c328802300c63f6c1a7836704063b8c2fd87e70fba1fac3fe837327c209642c085b50e1917ee3b485e28be714440308021003e204448388e30b1e13a427588d112524b0c1b381e1029e22cc0ec8f3c8b1f014c02690568acb1f8c24685c1080e17642938525000e0fac1e3847308ee4cb48c386ed23ba0a5c46490d08a9b071408c453f81ea0c1a29ec0171e4a3e52059c499097101ee7dc80b70166125403d85db251914c60198af08227061c08943e18d8a1ce404d801107c10f361dc83ef079914b61fa8039019a049435344cd86520c5a235c68d0a1d116e18e9081063110e613886ba88670314924442387ea0fe47424421864e0b548a6911b25b24c4a139c123150104ce31d835704b204cc22d839f0f3d03c60788da5073e364a078c3ab1c6d019e3938fcb0ede1f1426680658afa19a2020cf8d1dfa3c0a01fc01700d64ad4126864a807b005c493403b8b7a15d429e401d86321e9418d401b8072109c1fa9038802f3cdc01f801700762214327801d108a00f444480410a761a542b7887f0036220431b85c10bea1734438881504aa0ad41b08eef1ebe108470d403f807600fc00e8845007a222434a879d102a0ad4713403f807a00ec444801d108a00fc020855d00ca21fc34a879d102a0ad49d24065807e010429f403b802e00f400e80410a7600ec4928863121a48dc41d8681070e22a201dc639008214ec00b801d01e200ec34a92370036170429688bd109a1a041c3888e8077010429d803d00ca00ec0338a0b119e23cc2d8932d08722384764890281e316dc020853b007a0074078886710ba1a5491b835f0f660db44248813058e457c0fa8efd0cc903c600b806501e21a5494593330f660dac0f08ff281e3010429d803d00ca019c505803d01e220fa083c05f0ade1a5491b83090c9503c631c8fce802f16fc00b80f10ce1040670a8c7704e23712078c69301e100661368dca802f0d9c0788691002e0e4c34585911da5005e03281e10032005c083814f09fe4c42078c03d264e244c41f827301e207d4080888884e700f441f932712260074433836906ce222434088ae81e300f400e8867107e0ad43ce803f1b820d74078888880af015c66842078b7e175c303413b8b6a04ea0ebc2c721e500f60eb8423040e0ddc21985d1056a11ac9a887cf1e5e3fdc7e3801d0f3a00f401d803f00824e0434b834f1b8a33ec70d8c7717ae285c13980bd00da048c7638421011248bc35b446b840e075c7fb863d040e00742df869720063cdc44042078866108c15a83770ba2075c103863d08d616fc993801d0f3a00fc34b90031b8a07d4484446b923211ac02f92cf041a1bfc3838720840f108c219835d06ee075c9a887cf0f961c0c76c92cf0f52081c7c3846a886710cc0eb9381107510ce0eb883b06d220542df834f084600741bb8697200620d47b687cb1db21ea41b388188847108c07881d7003a218c1b48423803a075c4319381003a075c4318367003a204c00e8849108a3fec9f185650cfd107e1aa834986fa1532112c3630b6e147c0fa82251d9e0d2433587c10e0617fc3c24349883e10b4488858e844b0d8c2db87810f161cfc3cd87050f7e09ec211866a83af0d2479b85f303ae0074219884510260d8c1128857204a214a219cf370be6075c219881506be17442db8541104d10ce79b85f30866075c2db85fb0a620d8c30c863f11cd18662e8917a8bf70d8412a85d103ae19442c58f5f0f820ffc5d28eef0842001c767887905aa1ed2219c1d70b6e17ec30c88190866228230ccbad0f8d10ce28f85d10b6e194412a84330e3e1f044368ba50e061e141b181f51d9e17fe210827a8bf7194400e88451026217442485651dc2147c16387bf26d21eb22f9c6370c7214c22b2c01d0c7e214a2a0c63f22f5136e2ea93e683af136c40f803f008214b42a0803b00824cb40eb822510463f9c415454d84b64f7226dc54d007a00fc26d85b9007601042f9888f265a08942b245f38b720d6c12c93df003a00ec020884d1ff64cb435285cf109d16161ad86a48acb224c7f3889a8a9b00741a4854d108a21fc2e8836106ee1c3c2c5454d803a00ec02086390a9a21347fa932d0f72213c75e900710a515362e88ee10f723af47684531869221fa296c5c1103d13ce2df853088bb4f64809401da77a1174279852d10763cdc442801d0cf200fc9f181f5115242bc1c181370286201428783791bad14b622e846a89e700747db8ddb12311176279845d09e63cdc296858b069e49e44ce452d803a1ee475e8fb71bb620d2279c0411e6e007401d85b91bb614b47db88eb110218fc80386391dc20d8c33d88d90f821f0c2c2853b265a2e9438186a11212230c76781f5201609ec2798427093a22e2296c0411e6e1f2c34e8ee10a5a14ec43f452d8b723cdc31b858b276e10ca279c01d0b92376c47d44e5841a017a235c0410a76243222ec0410a7620ba228c0470d8d10f631b9010887300ec020840b09ee47fa219cee1075a0d6c43643fd84be42bc16a822325823ab21a4c03f00820e42083c49d007a01041a4401d807a01043a9824312060104479801d119e40643b787c30ed6)) (q (ReplayFast.packedGroup 6 0x27b44cc85d105aa1f2c34e87cf1e5e0614086842106360cfc1068a0b03260a2c2bf866909de13ac4dd8fa9139d282e16a883321ce273c3da84f5029528061af89231349108616a84210632269419083b1069e0d7c4fdd38113ad27b616a9279070642bc1a781270762420c0cd49c98c7e19fc3e586bb277a275a4c5c5e71de92426163835106651eee28d87bb0cd113b62768908924f055c6c44923864e4e6a0a4cebd1066248c49c8385138e183c80389cf138614140a44925870e48da491c18521163edc4cc891513a904ce1638132923b07cc19082fa92331ee493949158bc2097c1c18223215e0ff497080790561244e1b3860a92230c8417f490d8c6e402a484c355120716dc8b4901891f7268c1ad8a1491e7172443f48a78446229a475c3731e8e3b6c85848e780de04ba470c5bf0bae1a4c30248d9817a4762467c0c92491230e0cb80ee8d770d6435d48bf81d6064c09848bd80a2079441d48af8a4618d2299c63f0c7a14cc4579345155522e68278662915f18f431f88af0c2227247fa87b91d7a22e48579087140122e609b8532915f18fc31e853306ee3d1450045338c7e18f44bf40998cc619fc7c5876f2141022e11d8532801b08ac89286c301320034007808a915306b496c48a78bbe156c1f280af071e0ac4130825d108a00c408b90a88167198c3b283df016515ae2b5864a8cc7198c3e887c309d64262450c4652521198e45086630fa2229c2b790ab213d229e33187d11de619fa450c7d1210d198e33184f29137189419a466389fe139c3e887c31142229c33f8f8b0c2215ec331889a914f1f4485548a18fa242ac3e88f8b09ce1f443e1857b1142425c33f48a18fa23db4555489b8ba215bc84f48939bb61e22311c36f0c451e7672791df265d188e1aa86228e2f08f49824571843a15c43264713849a08fc326470d8c7607d43ce87170e1a0e8c9a98712911f16f42ba8608911337c473248858aea1812440c25904f521fe1aa83731e8e1f2c76c869d0cce185c75b478f8f921e3c803487986be0d54508487181d60654097486da3c20b9c37886d10891005e00b8a7290cf005c54d4863802e248a42ec0171e41215e00b917490a7005c95e484f802e3132426c01720cd212600b88a689f3005c27c4149802e0522422c01725f9210600b92d2907f005c9ae4145802e051241dc01725a920de00b9298906b005c95a4831802e464a268c01709a120be00b905a9057005c82c4577802e15da413c0171f5d208e00b8ff89043005c6bb481f802e2f023d1c0170f45206e00b8eb49033005c7ab4815802e3dca409c0171ea5204600b8f78900b005c7a647c7802e3c2a018c017006101ae00b806a8f5f27cc15a89b68f5332041368dd48f4b3cfc3c793708f3f047c08846af8b961aba37bc04b0ded089632782248f3b0d4c9c4479b8c9e3d7a3cbc65314d91c5e1ab871685d318e41744793809e3b7a3c5c0d312290efe2cf83be8e531744394448f880e123a224c11b08911e1e07491e881fb0fbc07e43fd87060ff23c0c5051dfd081e34982068ea702fc94f47438a062daa39fc0bd27391ce62de89ec80fb011c03e41a383463d5238fc5c126f11c3e2ec92868e1b0b1c9bf470787024daa380c639257d174e32985d28df700e491046f9802e09345e0401b884e002c35b8089000a004400d46f7819a2d52376c42708651b7e85a835506c224ba363cd9d074238c235dc69d1db20b1c8a4857f06651aa631f92ba8cd716941a6466581ea0c7a2fdc32706ca4c7c8a881192299052e00b814b1f6517ce208937c8b1f353c670818d1b6d1406094908d1f7d015e02b85d9009a014c02b847508ee1044287443d8aea245a1b3c5910b2e11da02bc05711c6140440840578be60d9c21e85fb0d521fb4241849d00ae163c3fe87ed004a0f5c030801f0046018c216820501261f742598c6b03ea042c3f340578be61aa401283d7087a014c026851300ad17ee21e866b0bf6144c029804d009e350c22a8c9c8bf710f433580610bf6145433245fb80c201342fd81e103b232aa335c6bb0cd610f40c681991f0a2e9c3e846bb809e144c6a446a986ce1a9624e851320351a36073811b226919ae026851319b510f62f9836700c2007c01287ef11ae19ac3e787d1174a1a8421e88df0d1a22d41eb809311ae008c03186a5093a12cc0858205104a21d40fa8ecf085a109463546a58fde018435486bb03c21a9235dc8d70046018c24e84b302160814412842718da21d2354c04d009e351c66c818d0a351a96026804f1b4e333c0c68d3c8d1b0d9c20585c724fa4c840af92c2887b19ac3e5869d087a22d424e8fa9024e419444a882506fe4f02335c05321163edc46d8eb110a1199628986648bf7018402985fa8be719ac34685f28bf707846d745f386ce17ec2f988b48bf70d9c2fd85f30fd917ee03085fa8d1b13bc34687ef11a618fc452468d8cd613bc2c7c5130b1d19ae3358f43101119ae335850180c207840ec85130a0119ae7a188de8bf7144c2c785fb0ccb078428045f388163e4a2e1c5c326c50d9e28883670be519166a184551a9118660c8818f193917fe03081e086cf01841b381e10bfe1fbc46a88df03b213ac6da45ff8b1e14042c085fb809a013c28a8cdb031a35222c0c7f909d620221b3c06103c20d9c46a87f903b214021b3c021003e) (q (ReplayFast.packedGroup 6 0x31543238beb1416048461f8515188e28540bb816315ca2d9407491090dda12b46124a15874e301a505cb8318aa28547e88a0a942b31543168647142a2a9c40f8a0a942b31543238beb0c5a28540d58c17062e08fc1cf8bd2942b3154323862d141608fc18d4a0b8b3a16545e149fb87ea2aea4ecc6590cb6143a364c5930b46112a07ec45524b61b2407e49d781921a6c35586bf0d6e48f4241808893ab36446c383a51b35273e6f7822b1c191ea603686bc8dab1b541e6469187fe4bba006c28100190a9634582a5030e3272345cd59054a32b2344cf83010d195e09186ac83e3064c8f2401b8f52006c6478425190d006e213842b1d19006634886570036006427f866f206e19cc2c885930b2e16640b5868b0d121e2c0f0808321e201a40308305041618d418481f110211ea67448c8b085a3a72344c68903661a2a2e3ccbf08aa387200cc01b003212b4348801b0cde40dc2c885970b8e0eec344868b248a06cc0f0850d01c2034c1b3401b8d22055c4fd40198d22006434585912191006634884ff0cde40dc33985910b8e1a240d98adb03c205ac1b4816700d2038410580191d12322c6f08d0b270a38fc74e82e5085a267a00cc69109fe40dc33785910d1206cc0f080690ce60da410580d30176059c32b8593228205ac56d85c70f52275400c89d9003609b467b89cf1a49006e348801913b233ec70d81230035006600c8e0c93ab275c4ea8e0d1b9634bc11889ce93ab27544ecc233046e37124ebcd0f192a33c4676842b032624c24eac123139e350400dc3f50035273e228910d07ea1b447468cd30d7249923d4cc6518c231dc63d8c87046e0fd42284101820231c43d449c787a200c24e1c35b04b216e498c8332937704a47c68efd20da3b0a280c4e907fe1402424c695109126be2929160934b18e47cf458584b216124ccc39f1e6124e6274926290cf0134433483383ce080a156c5a30b3611da03fc07900fe0ab240cc539252a4872000c047055e026c000869a8e73034c0d8920508de4b7a385c0dd249d1c061fc848a8d53193c838467d858e0d4431c86a88cc33f741d8811d09790a960c482a48bcf179c9cf461f98f2109c71e45fb9aca33bc1728d5e8acf035403545658aca159c2fd82e51a1210ac68645fb9c8210ac71e45679bbe10ac6f1456598be31e41728c6e8a87013c028831c89f307a41044395a3120e54135827118e90e561ca8c6e884309c420ec52f0039098e2cc85911afd067e01c8037006631a20a6cd13031a328a0a5c52f07ee159a0a4c57d0c2a198426340db8aca053200ec263033e275c06d89cf093a052c4d7814906da00744ec88330286451427a84e3103226ec208834f0b6e270c8bc866884c7067c4eb814b083a26ba0cfc0db033e273a06dc14b135e036c7c389d681b700744ec814906da198c3b7814b135e150c7a7812701b626941678263205d036e0a589af0a8605241b6801d13b202643e5863906be036a0cfc4f902974ef40a5893913ae10844e78355003a27640a4836d071e26642e8825b0cfa1ee40cf861109d6199a0cfc01d13b205241b6825b06aa174433e87b9033e21fa0a5c01d13b2052c4e3419ba2363c5c6224149a77a275c00e89d9029226bc0cd835506e613bc27589bb139e455c7d44149a77a275c0a4841d89de107427589bb20ca273a0a4d3bd13ae00744ec85fb134a0d7c7a8866702921ee20cdc01d13b20d540cd89c68a97105420b803085170b44102419f803a27644e3819f1db60a2a27cc9af106613e2131c36504c643aa2a1c4eb09d2275c75c89ba803b1a5400e441d89d612744e740db9db21a740cf8666803b007408389d4803b1ecc4d793bd13ae0d549998939246e0db42eb87b113323e7432c8543083a385460c801d218a0b0c4d28cc901b61c049ac809709ce16dc4e1932f137510769de89d706aa24e44cc88330a96306420e454b856630344cc8327061226946f99359050216bc664860b01ae47ea20ec2b3181a096c2e6864b1cb245042ae92111a6a320403580e101a639843058cc90b5e1ce40c98281083a187c19c45438f6626bc9de923706da4ccc3d889990cb220cc1b582cd064e3064325801d0566150c8a0831b1e2e042c6224543971e465a00ec3270c96157416685430a9614a45ec8205003a4b64622454b8b9a450418d89c7041a3d04385854a94030c9c32549fb82aa19ca4f6d191196d272612d837d066d108627a84210b46105420b8833108a1ed2210c1392489066e0a5893905161f2c34e819b0cd10a2e0a589390c7e20cc7db900726a227544e188a71331066e31f857b0afa16dc43f903b137626bc8a389ce829718fc1bc867f0f963b6434e819b13ae052c0cfc4ef09d626ec4e78fa9228a049c84989ae8297066c4eb863f06f219fc3e5869d029626bc939857b10fd066e0ec863f06f219fc3e886a10a320de40cd814b135e27241b489a48337139c9a6414b82960d3c50089fa82970de431f867f0fa20764350814b09e6139c28c414b86f218fc33f87d10dd21f4c39881d913da26641d8832105aa1f2c34e8f590cf2275c0a5810d05160c6c78b907f134a3d44808860f137645144e7414b85aa0614419819f0336025404b8127138610843da8fa9029626ec27390a48843273c28790191c9e26ea145c1d90c7e0de433f87d30e620ec419087d10dd2) (ReplayFast.packedGroup 6 0x1a6c361800321a531866ac81951a39315665a8d23031a35e2419d18f10664b025abc3bb26623b92009d37b16ae004a629c37d1ed5313e1dd847c989b0b5c18d4bcd8b722f3261fcf1717f91ac628f8655058e1ac47674a49893222e212ec25d1491270e76c869d138530f677292ae846b124c035414b846a052a61bc49d186b2ecc26f439b986a0e6c1cc8d80986b36341d28d8498633bec3074c2b8c063882614c1f30075309e80c876f0cc530966828e3505ca375a5ccccad0332347258bc5970b3e182a23bc007162e1bec5cc42d18bb2123423b87e283fb0b440fe4c2385ca09b44cf4adf800e10b42128ade97d30e3c18e42eb8f9a1c543e78ba503ea3b3c9ca82ea80f7035c03d4b6b9a9a4c3c6b8407780ee17dc2d64b2b9d323aac2a38e0495df2dac57748278b824db441341918322063c0c68cca832334dc0c88c9a88fb176423e4b13800e0fdc1f78c3495c7001c5718b8116562d8c61e842716252f465e883ab17d111de942847698433f2c93f4c1f809a014c23a4221844200c2479c63d11e530760ec83791b45306e74a8ea91c0530561ff8ec498270afc160806a80cb13ac0324c1186e60ddc4a041498cd205243334be189d62f825ffc5d925ce11ca5fdc5b122d51946328863d20663eda032d36906e602649ec87cb098e1a740324bf78fc6190c5f5c5c1268d2f9677e8be386de4e0a195c32b00d52f8677d8ee90ccd2f4e3e58098979b16c400e4a3b9476242a5e4cf6924110a6693191030e7d00fe026803e851f0a3c14c85ac978f36d46a6818d19bd1e9e7ff86688d17417c33442f184920bc2152c2a5195234640c98d56854b0a94650818d1a210a960c4818719310536152814d0d150f863d383e10db92f0635a8432822703ac089483fa6b620fa5dfd3c31b752ef642283188ccb18cc3324bb99c12366a357c6530d5d0a9609382a4959316c45644113823a044a5b7c3771f5506ee0dd8b6e84ff0fe413f41158236045240cc24910312ede2ec938a8a7b150c29e48278c66209a298c0c50a61085e10b831a80b70dd402d4bb5976a3a9a569c1bf01e303c456948bf80e222fa5dacdbb0a2a3a825d9c50f0a2610449224ba997523a6c64684271d152ec61c78552975f0ddc1b989e2968b2d147058e35074636425d6d24302f52eae092811d1a592ea65d48c85084a32225d4c42b085a3a1a5d3c0cd017e336a2a5c54b248907b6029910f07ca07b25d0c28b04152e7e6dd8d73030e354a5cbc1711589024e86f8e7501252e5606180cf197d29965328db8971f031c0648e1e8caf114432b8d2e971b06ec05c4b8b824204746764b7ba7aa36725bcc2f722e12dde1dd83bd08ed2dbe15080b896db02fc0628c5c96d713bc2748a0696cf479467d4ae595ca36ca176c2ed06d52d96205906e929b254c496835b1299208e318862f1045247e61b891e96bf12b422545918b224b32006c0c100192d766578d5b0326347a5adc3991c312d6646684e912012d5e27489d095df27dc27589f4958b2b145774b27a1ee05ea576caed164e32940c68d14964f06240c38c9e92d72c9c4b684eb12d500fe06a803e96ab15cc0354b47968e129c25686c90c692d1e03a8b4685e30bc4825490389d6240a5a9cd1b033232aa532ca6519c506de0db90a2969f103404144478b26168c22349c7873e360a409c5930b46113a145c28b05f90c0e40989c7165d0a2e1458302969b48fc0c04b2d8c6e41022b3c24d0acd0ab68d882ac84d309a45964b49893a4b4480b9374967b204459e4b47a22e11125a2cb45073e0eac6d14b459c2e0e846c34b4383ce08225a0c5431e5201aa59ed3d300612cee18c884507a20a7a59cd22b2452053a2f2c5e505552cd651184eb14411c8e1af899e879f0f3c391492f925e0d6449e4b2f806220441e2427f87ee0fcc7404269965e38cc1ce8e2a81df09a413f80ee950304845404b2980522ca258cc20322162c62597c3a1074e3922596cd9f1b1e0e646cb400b885a002a4f0c3430c691d264f0874900392b460038ad1178a2f542108b8c88470fc42114b11962208cc11d8de4965300b40a74b2789d213bc4c44b15808e2c520f6c1ed00612c9623c8b2388ea103c1f54011830e063c6b5400b80162c8c01c86ab0d6e10b4913801120712c8e35b9132963713e41048b198a5218d2135c26b00392c5e01b852f07ee469a58ac049008a325a588cdc9046a390a585c0eb0f3d2c26028823f00d52c1e069919a960732fc6b181931a552bee06480bd19b92be601a91cc95b3033456c46bd87ea1af2578caf11bd52bde64591f319b9021e8f5808700da334a344ccb118ce01b43444567809a159a376cd6318ee1bb470d4af5a452024a579c05100d52bc61fc90cc8423078c1084aef9b1238541d38e0c83fb07f417f4aed9aba32c40c98d2095cb33740c68d4a95bb14547114ad9817e3372569ce0d1b120e8470c4acf9c462b3628a8e1e8d13319c67a86891a41289e06e8a26889b16542d3844c9593162c31b90da958b0acc5624ac78bc24c32562ce5907520e946c94ac3859a0bfa55dc18924792ac6136801c954f09b420e411581ce045254dd04507ce29ce1e084b294db01b43444a65831a3542514c18d19d5289e9149266943b012c5a94a1580c60812296c6cd0a591ef62e087bc941728545058c3f165a14542578c46942b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192432380010b3618c42c981cf007e08cc27a81790c0a2174071801718b20b0c1c788dd1671073e00590ed0002164c323824b0c92001c1e385a3230e08e4225801710ce0b0c46e81ce8473164c32386490b3610fc30242339c52007c42e41cf8b2619c400383c70a4630345998ba3141a1e441738a388343166c2c9860a82c305841194145933a303202ac007078e148c6008bcf18922e74963826a8017002c000864727d9002e00083a9170d000600383c7028a19b4409866d028a2b8c2798145001619b400093eb0a4a149c1f58a1302e2191c32186031626015456f810b166a06845be8b73170a2b2c064823b064611da0d0c0070072005428a8b9b1602310202ac15b000e2dfc61d8be716222b845b08125084e14c2000c00b0cda4fac0a285250a4e0fac2c9866f039e18040718495007a00fc5898b0908a6013c0ad8aeb00aa247c7d981a100022e1c08e8b50839f05142c9866f001619b42cd82390c96056c7d9803f055a1e4c48f8c4b12d6073c99a850a847305142c9866f001619b40b8856718962b7c0ad8edf1f662d6427588ba818f001c1f783f51859002e0a28007078e19b440986070cda149429383eb0c862c4c3238a95000e05c4063823917da2e145738bd5024a08dc0054239828a2a5433686070d2e05c4063852d0c8e149429383eb0a4608e40ad810b1f66270458c804f00861fec5ac8b3709de11da58cc10902b616944028edf1ce24a4c4b592d916962e024e0c007078e168c900929100c23b7a303c59b0b26181c0a28007078e19b44e0881382e2204a4e0c66d138205142c9866f152a05c458c93ff00252c660a28ae2952b051454a8647233d2b8e0ad8fb2952b0514625466d828a01d2296c5930b3618240a2864305e7312c5c38515188505160ba82f30a5a051430086030c9505160a282f317a22e020a2ca950cda0bcc34a84f50a1e18c42918c3f0c620bfc0a2836a952b0bcc8cb452d85e614b4325869505e62a54296864b0cda058c0bb8b1915c613d4285850f038e0ab258cc63127d60bfc2d29412952b14b452747498242049458e452d8c861d240b1852c8e93166c2c993eb0c1514b617986430e92149429383eb142608ce0038b8718862e8c5998b6917de08cc2968f8e8e930bcc321919685e7058c32482f30c8e14942938b19002e2bac1f58a95162605dc3a4803d009e01545b88b868e932bac00383c70a46031c3a48b7196662a045b44b198c920bcc32385250a4e0fac54a817716323424575800700722e1c6218b3316d22ba409089fa96332a543248647000e00e41e385231a161d245d18c571603076c0a54a139602470450942f38c5e18a4291824705e62c62553c0070a462b545c88aa718110ea65ec83a91819031e00a8b71018e2b2a1c6c50d071a142a000c045000e00e434d86bf0002432a687c007078e164c2948247255d342e00a8b7d019e2dc24cec99d21c2438a580c04b008a2c02684c62900a247041868822967f030c3ac45bf8b7e45ca59bcb3f16e6047c59b4b3f823a049459f4d05838a4b62646c3731fa52ebe5d789f906de29323acc4550eb127664ec8d04939f32344e74d058a1e3dd42894cf7887e467250ec22f143933d60e280f081fb387c70e8cbf1c3603f46b145998b323d6a678c5d92552182a674ce11073e38b220ece691ba639541ca841c99b3048c66c4cdb8b82165c2254cd9823e33a265cc049008a32e266ac50b1cc504ee1fd813a99a33afc6574ccf9db22422666c08525d9332e12c865525fd0bae31d82ea98430df461093828eb30fc43ac48858b7a221223cc1ad08f111f6026805308f90fa61e083e888f306a423c43e5841a4b92110d317221e0f941104cb5856a095413b4caf86ee3d82655c81121213286453878897134cac8a64ac7871e4c02328c5210ca108762b9821c8437086c2b98556914f2b1c4534067a6d20dcc0338b891e663282654c72517c5328644d92fa8b8b171465049c986fa2722650c3d52315322e1c282d5028a3164645454987a60f1477883d90aba152264dc58b075a16e400e49af8cb612744d746a98c721aa264cc25f058515de1ea8576839f073c18581ca96c71b1c72849d596c627524e4d0b71db62722335cc8b0c6219aa5afd1850b822d7a10ec21d221d297e52f8e0e8aa7154c7d04c69902a2cba22fc45f26f931866378fde94e70fac7728a72802331840088da296c731a471783ab1c252d2e5b1818716952ef62a18bbc992f02f48804c8f831243f2646c22d046e37aa633c0710186319c45f8483241d322e84882d519151b2600383c70d91322e417834c89c7099404144d189a2138a644c24706392e86123820296472c8c63a819519392ac61248ba094bf297c6e68ab118f9321e1a991d8990b01bc0388c5c9647065c63a45978b2e167c304494d8bb211e4955856f164524be497894c98f709845a74c798096011466a4c618022318263acccd1ad6064c69c4c71a08a3c548ff428d8c66085a0f5c1eb051a099a634c3a9074e382a008cc690022344a637c5990b4218224e3c0e924de4b721cdc39b1b2a271c6c54c6da7ca38541ce8e1898d739ac1d48e2498d3062c0c38d3898cf02f4627c8bf22fa48525a9ce7d031e354a497c92f06ae0d8c4b14a299452324a157cccd1a7206346d14191877a313a001c19116a63682000c2af0002) (ReplayFast.packedGroup 6 0x174c65443498ad219348c7926a84434c5c0298220850f20cc8c78245269100fe1438349007e14cc1c483fd14fe25a41bc84eb00ca02643be930b148514ce143939113e60d2453f803f12d2076453e8b6f136d00fe1a48a7f050e00fc1c4d39114f900fe1c4865f250600fa1c4c5330712290a299c06507fb1bcc53b4349850e0d2453e83690b7d0d261a4865f07f90d26143902906910a1e9de828714fe24941fe437586ea3dfa1fec243007d0a1e50f93bd14fa18e41af8287148600fc1638373256e18f46ed8a7a87cb13ac3be4287a77a29f450f89b71dc21ee475e870f07fa25a438b8969136e3b843dc8ebd0f823cbc38190791efa27cc3d782530b420ddc9a885d1259e14cc14383e514f10ff677087b91d7a16e431c835f06f23e14965885f14e227cc1fe8a7a8e2f22dc09b90af1efa27cc40d8377013229da387c679116e139c2758a77093a050c40d84df1efa2eca1a4c92514860cb401f87af13e60dbc12d9381069229fc39b920b06d2287a1a4d38109e61a5c00c933302c625a438781d922ca29da01fca4313e60dbc53e8355007e29e42d887af0b160d243e28a7f0e620ecc0ec93ab12d100fe53e8a4313e61c5c01f8a7e8e6f17443928fcb1e5e1f4c7b6828709ca29ea38bc8b710911c3e4f9837b116e212453c870f276629f2387c5b12112287c379c2cd08bd00fe2e8837d007e26da364c7c50e621f043818277123a0eba358c49d0b4519de24c89ba8ce316e41d6466f8c7e3d2c24c8f2c8cdb0fd427d8e1a8c6b0c3c22546318b320aaa317c5d9164918a64fc8a2515164b3c4df46078e2e0c6a2f8c5b90b6e26e2292c36520d511ee64c85248003000423d45e1800227622d6c0010de516960008caa84bb000412e42d180020b422d1c00122c10a3e000828e80ef000403b459b8002450229ec0010a79164e0008a1880f7000403d430780020c1a02cc00100b11616000922c81030004040456780023e5a29fc0011e1914d6000928e8a5b000438745298002482207cc00101f1149e00092348a4b00042f845238002458a079c00101e513ee000911689a30004848447780023aca22fc0010f69113e00085ac8897000431a43918b7216dc4df41ff83fe0e42020c3550081111e19f8bb88843000432c89e087530b3418d434b930e24544a3404180822462195ca2919e50c96795800101aa2f22179c37312b90ab6000853e84d71744610423988be11d2033c35500cd08ce9978c708437049c59141cf89a23e620d0c63b0d610646727819082c313ac618414b8c6620fa063c3551dad01961aa8064802f047c00b40b38bc2086a022c04513ad01d601a89fa80ab19043b1403f8b72161200bc22d0649005632080b280171cdc1e4400781c620d2000c007078e168c31785230b2614a4000800b00c6005403a8643007e052c33b8017089e180c2ff820524ea051402a403f802a164c0a58677002a00fa03ac0150016000400383c70b46164c3378017089e01d40a88fb3018e05165ac84eb09de22ea063c017029601d4085852300161fec2d28631000205441a585e3002a164c3378c0115c22e747e28271107901d62d1800b000e0f1c03a801500c2000400b920108fa052c5a64075802a164c337803f8016000400383c7088e005c01f81511f6601d45ac84eb15be22ea03ac00b00a6031c00a804d000e30bc5828c3b15c20ee43d4403f802a01d200bc01502c2000200ac00b002a191c8f84015801647c400a800102da073a005c03f0002005c0708007078e168c2d2814502a2059490091551ce2002a0a2c075007f005c01f8603007900fe01f800102d2052c294863105fa148c0b6820910c605143218ad1154e4e044ce4145807e00040b4814b0c620bf443185930ce2051201fc001002e03840a585930c8e0cac338803e802f06849f5800103421be41198fd1002e001c1e384470296164c33b88630b3618c4294852705f608e403a8535021205940d881af00622b7c34780ab133a2ebc5f942398c620bec00383c70a4630045f38c49173a4b1c1708791147108ce00087a3034306843218a4e82c3059403a40178296218c000863102ae05a40b6816104660bf47e8801709fe267460242338f4600020b0c59b0b262f0c000816902da08cc29485930a4618c417e820902c219c44ce42338c8e073e3248d0f039d058631882fd0d92001c1e38bc516422e4456a876718462f7200bc629002d052e000801502ce01d200bc1b1035a208a00ac16f0003005c8f8823302160002005c10910090006000800b0472164c33b8863000e43b40b08643002e00e4292852707d6284c4ce8b7517ba2e446048015024a052a11cc4af0467002c0b0860300024e040b08643000e0f1c8e880170016000443185250a4e0fac50993eb23ae18c417f8c13133a2dd459084fb002a1d2457c4161802e0004318907b0016005c325860102c212bc1794161801643b400b864b0c0208cc02682ad0002001c1e391d710ea08e44398447000e0f1c2d185930896010c0b042398016005c32586010906310a119c00b002e00042c98671179600fe4318144802f002c3238649049600fc8e5823301c6005c01e87c7000e0f1c2918525141a28ea119c2330c8e0bca119c03f0002191c32491cb02e6073a01fc327007e01d20e7c0070a46303462b8ae908422e8a01fc00b0496)) (q (ReplayFast.packedGroup 6 0x6c40d98d63197e386403880a10d861b0436d86e323ce33ec31181671c2902860c28e250362069c6b181b31c3203f41198deb197e0a14153807100ea47f439f80a1017631dc3e38e1d07be484402f88608467014403a8852838f1b8c28584c3117d03f671281b31c3206c465f807501fa03840358af31bd60a9c142885481fb01d407e805310a503f671281b11c3e2e540368d2b034e32fc0c28e1d01fa204c1f883e1073101d621d8d2b00ea358c0c281c702a22d9a0e3c767064201d46b18d89158a05de0ad877c80eb071c3b38075049236240bb816502d208ca124c075024e071c0ea824903aa13f4711817b159a12c47128591227a4e3a124c075038e1d9c1908b9702ef0c84034806309fa29cc5aa864a80eb01d4712409fa43e33ea03ac09f1b12071c034817700ea388c1248495159905de0bb8c77013e36240e382271142070c70f8d2b0ec6470a03ac09f1b1205dc63b80330ece04940e38321062632fc03a869b19ea34aa03accbf06263624562817519f601d42298463191e122470f4075844e01a424a8e1f00ea0fe470d8e27077615b47914177813e1d9c19081771c4a027c6c481c70492467456742499b12118c567409f813e1ebc65f409f8ece01b4695811f032e089c0348185049231dc3cf8c970db21b7422986b5013e125493184811c3d09260368d2b030a05ac0b28e1519f60b8c98141c78ece110c6b181c71b1201b469580eb04921b64371824d18ee38940d881b3197e3864038816b0c463852126ce250ece38740e38d890886358c0368d2b01d6092436e86c507b606140d88cbf017a485492d8453244a387a124c06d1a5606143cf41c7830a01a411387671c3a0f6c2218d63086631dc0e3824d197e031402585ad1c4e09246e28531018a00cc09281d506423c9c56286d11f1e0cba2d6c76703aa0c8411383f3158a03c40ba81c10cd909360628033024a16b41268e1e8b5b0fc4022424d8096125422990d50d8614c435541c7886631dc062803308861d9c0928d6307b638741138069030a388c0e38cbf15ba387c24a8453191e4354361911d049a389a0e3c767074238940e38e18886716b4695876703aa10ca0bbc177158916b63b3818503aa0c84562817116cd110e22185ad1b1114c61f784ad1c35110e71281bf03aa1d9c19080f087b70f6c21dc06d0ece10ce1908cf51c490f6e21d8e1d088638940c28767064210647118d2b023e36242988d6307b632fc0e380f087b734ac11380bf07b6044c87286d908a62b3435a86fb0866386c3858c7687b734ac075804b044e1bec70d879309621b2c67d86bf0cae0f6c86a45318ece0c845698e248887110c2d68d6288871ebc65f8d2b08321d9c0c280eb00e238940d98e190f3e1b6435a86e324c6188c4028c76887738740258767044e06142218c77006614c46c4806d1a56047c21d8e1f171e0fc479385ad0dba2c2c6b1443b8ece14c46c4806d1a56106470e81850876386c1f783b90b5a358c075879f204e1b622d6c1a71c4914c62218c77083238743b38227024a03142988e1f08761bec70d45319c3a012c0c283f10a6244bc6b186bf0f0e48f42d68cbe8f0f16b42e34443883238743b3843f0886387c70d87870f2236223c3ce1d0ece01b4695811f0f0e1ebc5ca48138b8e1ebe0d88e248f2304940668787844e1bea3b3ce0d00d2018c410469b818a089c034869b238614c435f8e1f08322aec22984948cdb34ac2288cfa8ba7070c71245ad837a38921ccc4b119f50cbe0ba8cfa832f01b469580eb01ce1ebc6b1406d8ba633ec01a8bdb160e0c4c65f819703564fa48aa80bb01b20c2c70f8c771c1a048c0368d6302ae388c18a831124ca273c35b866d0d5501b6583819703564fa48aa8e1f0ba633ec5ed830b1c1a048c65f80d918ee01b405d803501d203d419786b724ca233c92588d91c46106470d816f1c2a04048f488190d9a389c2d68af0865f174c67d819706163834091929a832f2c1c65f8197035a38920cbce190ba633ec0f091550176036470f8c7700da428c6b180e9032e0cbc70a816f1c461e4471284c308d50cbe0cb832f073204bc70686e7061a1b1490d8dea8ba7174c706876702ce38541888b5a8ecf2f6c02c45d397b60ab40d48cbf061638640a88d63061a37ac142816902ca059c63b8e151ef6230c2e981008dcb0a146f5830d01e1184e6b180e91c2a31dc30986cf25ba1e1c16f8e0d125e44dc3b346138d6e1b94309480582d638523dac45324291ebe0a88cfa8f53442493247938962443467d4791971e01bc21590fb01111df667d877383b247923b3ce1505be0b9c5d08dc48ec70fc41fa8e1d1c3611bc8224749862a273a39bc46700f51c5e08e81211a564b6467d470f849e1f1a126c24d049237141278e0d024a049c04a870f197e358c0388cfb05ca13a44e3470f849a07543878c77085a12c470d470f849a093c5cb408795f62bdc57d80868843129c21046458c8a32722c4c63f0d3e4bc42c44623865e21c2309cc8711cd0116036803300890d8e0f080df0ee500be34a917f0bae182c91b928b0cb211a41f58ffd089e0a3c015802f0682099a1abc35711f60d8c1ac89ac86af29844e883571469174e17b8b79250226722dfc5b90ce24b2413b4569840200ea299c17505fd0ff677e812906e2226c4dd438986aa096c31186130c2e) (ReplayFast.packedGroup 6 0x3c465b808701d21fec9528f0119ce151c2ac888306be246a074c04f193e014465e8c9501e232dc0118063040a32540278c9f05be1124368875b00a232f40788cb700a6335c295853919ce08bc2a383f30ac5021e0278c9f00a232f462e80f1196e005c658805319ae008c0318cd307de0ee407482df0892021c368826f0e760814002852b0796109c778860119b903a60278c9f00a232f40788cb701d21fea043ccd3009e327c62e84490d961b443a086b9010e014c66b804f193e046c07380011986014465e91350832489422983e30c92339a078c27110d903a6669804f193e046c073805319ae14ac36a80fe802f008c03180e9002e044a03ac0630046080a00bc04f193e04740298cd700a232f403180370452005c66980f10962325403a86d1144e1bdc66e40f1802e334c0288cbd009e327c62e827110da12c464a401780a232f41148037009e327c08e805319ae0c4c1f7801718ba2db413888ef0d4e21b421686b5192a33848ed815d1949005e0788c9502e6338400b851519b9005e0788c9502b20d3c7c48051197a08a4030806315ea07540278aed00a6335c64f811d161e106437d80cb002e0012078c04f193e014c66b806100c62bd420c868c81d3014c66b804f193e0184031810b192a03a45b68ad9144e2bd420c868d19a503a616f804f193e042c64a84490da21cec3668035023a0004661805319ae014465e80230626287467380f1196e0bbc08a86a7045600140bb8cd301d2008c50a41778a724b1208ac05319ae2c3c1f784fb19a503c616f804f193e042c64a84490da21bc401a811d00a6335c0288cbd00c60c4c11481e3200a07ec37b8f2718ba14ac66e83ef253a334a00bc06100c610dc22082c308f60a3c9b386de8003013c64f8001002e04540788c9482eb0fbc2588cd2822b042c00b800110ed005e011806305be005c089c203196d005e000804f193e047c17282e1192a33240b3817102b605d46588c5d194a2bb46708c85022643fc36c84e917810006000801705be0c84011864b022a334c25892a513d9005e0008cdd00a6335c027805106420c7464f8ce5197a08b408f801706361c6c16687d502ed045666e804f00a20c8418e8c9f00a6335c6728cbd045a047c01c8115002e1c6c0bbc6f7196204be0d985fe822b3374027832100a20c6c16a85e306a2332408a82f1196d045666482e5192a12bc0b38ce10a2a32c2000c04f193e014c66b832100a20c6c16a85e30c960b34162831d06da339465e8061003e008c0128b0f161a04547898601000217a491c825307ae1fec6698cb7025e1bd4108827d04cd04be25a84b70e321cd400b83cd079e242208ac05319ae013c64f8051197a008c20c86491986047c116811519a60fbc1dc86fb07921cf437e871d002e0b7c2e28051197a1fec65b8211056e1804002411580a232f40278c9f09620f5464a910d0da61c7400b82df05ca1fec65b40f194ae0452074c52b079901d6173844880db01248154005800a362403680e900ea065c581407581e2388c0bb80051b1201b4695807502a2054c67d8c77023606f465f87a9025d06f60028d89032f01d49214177800a065c6c440f1800a249a074c0051b1203a4711816d02de055c0368d2b00ea05a467d811b03c202ec27f861281d300146c4807501e2455407440f1800a36240368d2b02ce05dc08d8cfa81d300146c4807501e2387c0028d8900ea03a40f041b99faa0fb2074c42b1c4a139c0028d8900da34ac03a80d301d232fc63390fd1ac6114c2e38151153503a6273867301d105de0028d8900ea059c0b59155248633ec63b81971c3e1ea465f412fa2aa387a078cc7701a303640f04005800a358c0ec8e25240e34ac5b380051ac607545ed815b18da2b14255852681430c4402c409b890a3c9a002c005019a02fc70f809b197d001606884f3000a049c06884b11c3612ac71180a1197e01c40ec8075159a389496c8d2b01d2313c45f84530dce143435c8eeb244e467463b40e9898614343f1896a81a312bc00240a1800a12bc567809b80ea2f6c39b8e24800b389467d80e9243e1b2c35f86d70dc2028436886b9006a03c470f809b000a01bc0388c77197e034402687631502089c035409b80ea1c5c0ec81310986026c65f850d08de387437b80fd1a5611ac18587488137076403a809b08a61432078ce2303b201d45ed8bd708fe145c39b877b0eee32fc7ac8ed900e2026c3a9812f0262114c7e1836f0f2e33dc312938304ea31da050c1d900ea2f6c5668e250e6e32fc038809b0262114c261850c813f153c23683ec80eb02846c481771a5604740788cbf030a38940de8d6301d601d436c811080eb02846c48075159a388c04f8173013e1ad40788cbf0142362403a8e1f1c4a06f425886ec813f1b340788cbf0142362471281bd013e358a03ac0f1197e01d4433417781e2174c65f40f181e2358c0bb81bf1c4905de0788d6302ee34ac0dc8e2482ef03c46b180a11b1205dc63640f18142362407881c51a56049c04a81cb023a02fc0c2839301fa440436c8453038d07160e280f181e2049c04a80a11c321b940e442338d861b3c90f40f1814236243a981850d861b6c07e8d2b0d9e08cc1b680f1013e2f6c2c24233830a02846c487530d861b6c07e8d2b1c3207160e28e2481fb047486b40a1830a01b46958e25034e))) (q (q (ReplayFast.packedGroup 6 0xd8433881d51f01056e02680010f66302a07ec02101fa1ecc44a40fd8fde00842eb888511ae01340008061009e0d540f08aed15ca2dec0ec81270186056c0af93c10d11026e0109333003e015c471838f004209d402680531b5a06cc81e8ad9037e136c49087d9030a0004021804f10d6083c141838511660d540ba8d451d2235bc08e80fd01361b720bac05309b624842e5804d0002014422a845702ea1e6c21e8ea284eb0134000805300a237ec22a8dfe84730134029903d0002013c572818d08aa351200fc02100ae0bc4026805326fa104411c85070aea007c4688907122e18dc80588f4803f141c0268053004208e42ba805705e2197c9be84110bb2244c60f93bb028a007c17387f30ff224343fe401f95b60084026804f04ea163c83b801e85e30134029937d082217644898507183e013c9d389292776051456d88090b1e09d4210801e85cb00849d3422f856e246a0bac4550a8e37fa02bc36d0042014c028804d09b6015c23a8dad045e236c3e58b2b0d3a15d446b93a711be013402984750cf24ea417288d480af19e417a805309b619e41b6802100c20134031805704724df42ba83fb0b5610449d382f105ee1f3c3e587511eb21a740ba81451e920bee82e88f685ef3edc33f863f11d90bc646688c51176230401f863d0b923edc31b85b109321f2c8268651269e3d641a782c506624604856889080af014c26d867906da008411787cf0f961d447ac8057274e05d617d88cc825f014c82e8e9511d23f8c48540578cf2142c28981b300ad0086029817505ee1a5426d831306da0bc409780570732143c0df80210a16014c026937d07f616ac19b88fd11760cbc4d2902f10f90cde19b8eaf098d0cde30d84990cfe3d2401f402180a6136c0268921120e234428588f5066e4df448185ab06be00821ccc12f00ae141c285422f9f6e3e1446d4057845e13dc9d68056845f0bc41b6805309b613d424e805721de06fc92283fb00a608bc1cc892111c623d41ef84831d1d0e6684d86a10e9a0e6476688da873316dc7db89a50f961a74852834f02fa05fc08580851df221d2117c0530086234446288b5007e1f5c7b8878f07be1e9422c8da9045e1214243905485e30db402984db0cbe139c1cc80570a0a04e40c293ad248a0fec27788d1118a22d401f8f6d0c7a1e3c1ef87a508b21f343e9855d045e14543b087310b2e12e425f82b309360ecc17883b487330bd40a2436985aa316219bc32f120e22cc46884ed11e90cbe31e85c91f6e21fc44f8f4911210c4e32385428623031c7db83e5113d0086817888c803f008400f8f6e85f723c40289019120213d424e805721de04e446f92450f6e0efc48d42f782ea014c02686970d2a136c494891b1f6e1f3c3e587511eb223c417a88cd0f6e406446f85f312010bd627e850700ae0bbe9d6850a85cf141c3f642e180a6014447189210bbe156a0bac6950d2e0b9c0ba82e105de0584026805309d6415c27e900f11a10bbe47a869702ea0b841738f5d00a6013401f84eb09fa415a170c2e711e224a42008053200e26c424c87cb09ce3d6402b84cf024e35ec1b6801509b6246a0bac69702ea0b9448041758d2e0b9c029804d05de015c82b818505ce0b9448388e5028a401c31f87cd0f961d8434e804d00a6013c32288e500a2190c323855902ea3f0447e88f905c2162c2b084b91c76126c178c35f24810bbe27382e509fa241c472904311750b9e026805308ea237c47182e511aa234c275863f093241443dc879510490b9627a92310272015a170c051009a151c65d84551bf905d6029804d1d2e338c22a8e9e804b008c01283690b86042c0ba829f21d50b4619383a8856f014c02885d50ab50a96029804d009e0a9213ac04d009e1a5457642718a5a2fda137cbb71dca093627e87bc8493406432983ff04aa3ce2116c8370895084629982fa83bb104492341c990f2288a0e3c88706aa21ba017c5c10d2a4a2c32c850d16ca123401782d0838b0d5409483fd0f7242542758f04837b131419b41978e4a1f3c723417786f20dc45264175a5864e1c1eb415d86e242c208ac49d0a45044e9e383ac81e3042c76a40e9811e31ea043c03107a64f5a00bc2b504aa16fa000c001002e01d60c285fe802f000400b8cc9009e327c0b391e51929000600b8cc90002330c0298cd700a232f40278c9f062632c408e808703ba03a464a82f502e2056c62e8ca502ea03f401980750dba32dc1148f2681d3013c8f28c9e810f0764658401781e20d54078836101d2005c658808702ca32540a9805319ae013c64f806100c62bd440e8419205e1a3464c8cd3144e1662078c0171962021c0b28c95009e327c074816d21e2054c0298cd700c2018c57a84190d1a334c51380f1115640bc64c859881e30d4c00b8cb1010e03a40b690f1107903a600b8cb1010e059464a8051197a013c64f802300c603a4436811281d3005c658808702ca32541a7800119860184011806317422bd465b867505ce0d844434087802e32c40298cd700a232f40278c9f0046018c1898c5d0066021c0a88169194a338464280eb01d2334c1f783b9085a03c41e487350d32078c08940f198ba005c658808702d233840748cd3085a05446528c850002330c0288cbd05be0bdc21c8cb681d312c4043cc5d069e014c66b8051197a013c64f8023192a) (ReplayFast.packedGroup 6 0x50c3f580b51cf20e5c7588803018e38046a68cdf1d2636d47b685471012047400687cb1d4a388476c85f521624d8c3f340b58016018427b84d508fa125204ec037024e018403184c3167202740b1833f1cf1027600088b90c3641cc9c08808806f04dc2f181d10272049c01b84ff000203f41b6890106aa0e3c42d89c90c22187481f403783a20db401b8fcb0fa60004005809d1eda23f405a8ea6813b3f2c3e987270ede132a01bc1d106da00040058051009a013c04e80fd006e38046a68cdf1b6a04740068c2a806f002c87890370ff6014c028804d009e38046a68cdf1d2636d46f1811d017e00dc0f1800d042a38843008ea481fb019c1b688b9071e1ca4432409da0c620b2000c09d000203f4483812f11a21a5c0898928825f141c09740fd825e03f4811412f8016027407e800100c2125434b8929202e238c48388430b720d8415488f481fb0274421812f00c2002c000809d0d2e24a407e849508fe018c2dc83610f760764177880c825f002c000809d0d2e24a407e84eb0086241a07ec47f00c2018c28388d109de03f43bb851b03b22034282820e81fb141c46884ef0d3a1e5442140b580a601442fe8558813b1a54000409b838e026c1a888aa81370d7c0e340018016018404d800117be02740058001274e1234029804d0e86139c23f806100c602d428b87771eb21a7407e901905f6240207ec8cd20ba230205ac8f111ca3e8c01f409d8002025e256853a8003014c02680970e860274005847f091a1d1c9d3804d0002013c46688f11202051440490191a9e3e340c68fba812f0274026800126ae237c9998809012e1ec4432409d813a002c03080fd092a00fc7b3850909de02d43f940fd813a002c91b915d06da23a407e84eb11ca45147d48899024e4f0441440fda2ba23a42d885dd11da123446985cb0a42193c026800100a601447018e95183603f422b86010f821e1412982830bca215204ec5dd001611fc0308053009a027428b87770d3a04bc3a180fd092904be0278d4f00a611fc28b87770d3a417475385dd009a0004030805100c603f424a8509025e23f447b8575183504be28b87771eb23e8c8da81930fd903f6246915d025d027632f804d0002002c03084eb09de03f424a928b013a08a4999850c845348dc1b6915d0bae002c23f92b9228a14fc7d4845f0bc6094c09382c506761c9c7e586a10f8a14740c690530ff9027691b836d22ba175c32f85dd001611fc029804f1a8a08a495c9145093a14fc7d4845f0bc6094c09382c506761c9c7e586a10f8a147404e899d0b1607643fe409d809a0004005804f00c60b7c08584b319da2e2c94e8105013a319207ec0fd1ecd08a647e83df11a903f628185070289026e005809b120e03f4494822909d611fc7538fa30a16141c468422989fa234407e89290136083e483811391ea210c1b0890281fb026c48380fd09fe008c03190f1206e210c101888d122e07d46f340fd89d23fb4468409b81fa002c021848d11a2026c03180610a0a203427784f5016b0134005804f22aa163a04dd0230087002c0308495004313dc20593ad0a26405200fc1371915002e010801f0226002c4648053009a083c471837710a202d4131856706e62252005c021003e232411c8113003e0084005804d00a6238c9be80b510d61044483850711a216dc2d583fb0bb2193c26d888505c2026c48b85cd0c6e23d4320902509323fa41a7876d0ed61e143d6825b058a0d14459400b803e008400580430216341a021c00b05be007c0108e7700a639cc1f8804d0002030c0288df7009e34ec11c811300c2010c03180350236112473e86cb0da21afc3a28a1d1e4e48542458e7f045608a46b684ef2796001473d8feb0bd6134c44288f68017007c0108e7700a639cc0268001018601446fb804f1a7608e408980430046018c005916f04ea341c01a811b050a1d6411482031bb10a160278d3b009a00040618e7d050a1b0c90a8d6d09de4f2c73d84d311fa269443e4285809e493469d4275803e008473b80531ce60fc40268001009e34ec0898275050a12c473742758186122c3aa87570d7e1ad490a92631ada0564641400b80a639cc1f8804d0002030c0288df7009e34ec3fd8dd90452002c73784510962341a005c0511bee08a40298e7307e2013400080c3009e34ec1dc82751a0e0a14005848a850b10942138e7b02e6320a13ac3f10186114211cc113003e00849d388df009a014c107d37d016a0d9c2ec860b00c2018c161415f86e622aa089c01f0042014c026804f0002044c0af8199278a35120afc275009a00040298113050a057c3f087b102b5057e9998275009a00040298113050a36b4229815e82eb21ac1b9884a82bf142c09c815f10d60dcc645884a82bf04e405a924682b70184031880d0fc202d4131856706e61faa089ce7708aa39ca04dc51f0a42242a02bc051009e0b4200fc021003e026c02b93a711bd015e02b809b02260084172933302ea2022089c02101fb4e9c494409b803e015c010806100c6026c07e88e302be203207ec09b003e0084026800106da175c44280fd04ea056c1aa81750ffa16c431b820f18720c843d8836d00a2013c3f0831b058a044a107c051009a0acc14086310fc105d6030815f83c208e20adc5d7110a0db4028804d02b60e2c31887eb1146207415982390c6e)) (q (ReplayFast.packedGroup 6 0x12b472b40f582ae399a003cc0f000e06b42cd4007a40e001c0fb81c3023203d401381211c6236740bc91df0f62143c1d590611c523852090c0070386303c1564007a40e35a46ce824f199206241428e5d04ea340c01a8121053e0c2c72883a31c2a001c73083f124b61b0c324830d1cda01b46f94285981e0a1414fcc0f01e615345b142858c920c3418383c1222109d66078d051ca21614363424f819a031405f8e61190246dc66442478e6e3322120c39f0009010e08f811b001a38c46818247008507e62338e6a8203303c06480bd1cc233240d88736808737541208df3049e39b4021800502a205946b48c810202495435b86ef03f212c472b4263a47a332211fc53722a508e61fc80fd1cd908d611f804c83b70c8c0ed83b0840f12940114161873e09da0a4c403080a1a62017c4a105ba112a00cc4eb0291000e4f3802f0d2e27bc00187b9003227a427a899706c208d200cc4eb040d000e017869713de00644f8863f00063e3475e90070cf627942c193b513d213ac3cc402f932e00644f893a713de0d84017823513d2240c0b089e31eee279211ac01913e218fc00193ad09c2278c85d84ef1d7500be1b0801913e218fc2738ebb0f2a160c3dc8f8d0f3213d44f440039282006401781d90d2e000c11c402f805e279400c89f1046a27bc7c287cb0d3a0e5c13189e30a2613f480b8e7909d627a2017c01913e225044f3802f04ea27bc7cd87cb0d3a098c4f1828389fa1e7213ac02f128200644f8839700063072017c01913e2279c11a802f003227c431f867f0f961a7413a93b313dd09d624e865b0b46277c770899684c713bc103c795132d00be2878019803227a413189e513ce1a5404d89eb005e4e64103828313c500be04d89eb003227a44f3826313ca157401789e320321db45d2827513be423c4cb4275803227a404d89eb0cb20b342258275050724344f74275894e13ca017d28b0a1200ba131c01913d2026c4f593b913de16c431b8ec913cd00669df928b1282076491b80190d0a140c4f289e7020e1e241f684d68033026c4f5928b246e1a1c342850313ca00644f781d525c6278c2e0836284730e5c02d8da4846b016c608422f8c36131a116c23d191108a61b2809c842b0d6c12c85be84270b1c1a8826a840f1a4c32588e1000e081a000c0010459021e0008086800f0004003420f800216920f1c00118d107460008576839f000433541c78002073a0c6c001046905d60008c1282bf0004413414b8002052a0adc0010a9505160008b3a826f0004597412f80022cf2089c001060503f600086f8807b000401e40e58002215a063c00110a502d6000884e813b0004426409b80022122035c0011089019e000884080c7000441d40618002484202bc0011061014e000882e80a30004415404f80022082026c001103d010e00087a2806f000440d403180022052012c0011021008e0008030801b0004035400b8332344a000d3bd0001000e279816f2701000600180010cf2002c0308057001a0adc48d863d0046009424a803701ca35ec535850a806f221c1c7838510ca026c0eb88aa804b0004005848d004a2332011c00d00160adc011891a804b18f4443802510ca4d443e58ed92416010c455402580a6014402688dd0f0222ac0af8901182a20f2011d155006e2022006c0570006008c012886f001a42bc02188470fce294440b402580460d7c01285e300870e141b440258002002c15b8023004a18f40019155006e0004028804f0fd60b54857831b0fc20c8450b87dc806f000c0058051009a013c57682a503b217f45ae85471a2e329c0c98d54804b000c0008789215e0da443083851072200c0ec8b6e80470adc02b800300020094011867d11d9008e000800300ae0adc01282c70c720cb404d8022804b00344798882804718f495d400d89d613bc43e8fa910e5000e00086790016008c00184e7006e00340128067091a010c2f18143026e0b3c1b291550a22018c87585fd1f81018e6358dba8087002c001803709ce00340128067008601840318601058602742c985e2813b139c005802300c610d4957810b053e0c041b285e28087000c01b84e7001a00942e08066801b00dc001800d10de050c43e84eb09d2221c75c8872801b0034001803700ce141c00086790016008c026804f00c6080c0218143026e455428885c5013a20f4487880903ea315204ec63906be326c3dc8ebd09d6160483488d4808700dc00086791156225404d8be10086227a033c145028622ac2778890806f00340008127006e000409380c6806f0dcc41e90631f961f4c7b6822e8007000c09b8139024e00049de8037113e031c4804037806e22ac18882b70f1100de1b98067149223c2006c4f302c64e02001c003001a000433c850f024e000426981430fd6031c2798808800701840c281e1030a0034000867900a60134027803709a6050c001836d072e3ac4000800b08fe076428d87751d7a0bda01bc00d030a000433c850e801b0134027800d006e2f1c0b1804f009a2efc005860300eb191c4ea403780ea0036030800d02ae00dc73c81a503c100de0068155000200dc09c813706da19e4029805106ee0dcc0ba889f042622544d88898806f0ddc1b987e124f21faa006c0010cf200dc006836d06ee056a006c037024e000433c805300a20134027809d0ff2) (ReplayFast.packedGroup 6 0x4ef45074305a77a2aaa181d3bd155d0c069de8a6e85f74ef456042f7a77a2a7a17ad3bd15210bce9de89dc85e34ef454b42efa77a2ae2173d3bd06d50b969de8a3e85c34ef44a942dda77a28b216dd3bd14690b669de89a685a74ef44fb42b9a77a25b215bd3bd15090ab69de8a2285574ef452542a9a77a2a32152d3bd118d0a7e9de89bc851f4ef44cd428ba77a2742142d3bd139509d69de893c84cf4ef44d94265a77a2aca131d3bd1319071e9de8a88806f4ef45334023806e0b6c0e3834d082a105c16e8022849f05d413342478a161072122c2cd210a4b6497c8f1c82ff0f0c252817e84834ef4974423985ae4c1a11bc7830172004209cc0e5027103269de80c8846707641ba421f843e313210dcb270299080625385a283ff1ec405a41f986e21a420fbc25906a60dcc22e80990c4a07da0dec58d037907de76d93c8831f39f46dd83a3000906261cd8189031e0e841d58e0e8273013c32540718272056a02dc07100b5056616d8159069907b66cc83ab1c59041e1aa8ed90d3a2f8c30b8666819713c406540b5a666196429182cd064e041c2cd84ab0169056e27a845f05b20b5c0ad40b58c0e0bfa04fc8c91f3a4ce431b85b10c660b5c18280b5020e192c1f6805709b215748bb809e83cf148431341d18272491a0dcc06b08bd068e0f6855481bb03740d141a786e60ddc00140e9826a02ac07440fb86e603ea0d1d0a325b205ea07bc37905e5019e31982d701ee019a0cacb531b75063e190834f074e0e6a005c21b18ea002c6514189873636341ce83a31c0d044e1868b4481872e9c6d880c3195903ce04781128063166c07982d7006211e20c3c683203105fe20b802282bf080400640b78cba3ee406b8567016d0566132802282a7142c1c692368263042c27e85c107aa3f048a181ff0bfa4db40124121867a117a08ec2d726bd016e02d932312c9046e7108e63074a3902087c4a708950406a059417152103fe08b802281134bac044827a81eb07d46ba40eb8c7e126482887b90cd215ec2be903a81cf00ec44781e72565032e20581d081930dac4ce8006818b173c1ef866e817f17e414740b7816e176423b40bb8c6e150204fc4a307890176249805c80ef17b403b403985a600e2038c379182101be2049158805f1974017405d81b22d7a021c49f0a9100e627e815e806b0a2c2ba864a8067288c52581d713ed006e14a8f2a800f39ac0198e61000e34d400d8d0301ce046c01c8043006a068c0a98cc919021ea407a4035808600e40198e61000e34d400d8d0301ce046c01a8d9d00de06145bd818f206202e4728800508de03fc72e86d10dee08ac11b8df3061238c2021c0071a6a006c6818d6900ba010c6ce405d9ad201bc0038d3503260654664878b1ca1010e0c391e4807309f401c804300b901be00d8d03000e479469a40438086001c69a801b1a06039c08d9253199201bc0c281a71ad244548fe406f8036340c0038d351fa2078400280d9057229b4640405d9b3a006c68180070ee634d2021c0331cc203340378d9c807300cc73080071a6a006c68180e70236011c021806f00ba00e4356405d80de00cc0038d350036340c073811b008e0174356406f8066398405d80c303c206c4664405d9cc20fc411c83f907ea39747368e57013e411477287390c9215cc2b58551055601848958b76808700cc7308d9d00ba00cc7308d9d019a001c69a801b1a06039c023938d00730fd409040338036340c0198d690072010c03781d502f233dc21f845321be332405f823321a901be0198d69008601bc6ce4043830a010a037c0071a6a006c68180e7023603fc36586bf007205b464084fd244a114c0fc8262807300cc00d817d00724552021c0071a6a303c0c982471cd500e601c8e51036639aa01cc18501c2003402780071a6a006c6818e3126061f6c1228240806739ac01980e1247d00ce95680071a6a006c6818b7b23c9006e01c80cb0072006c73080e1247600e401980071a6a03ac00d8e6101c2010c088403380721b6435a84b1095e395c7338165190201bc91381011cd5006e08e8d69007200cc06980d9190a3204664847f000e34d425884af1cae006c896845308aa1af472e83b707cd00ce01c81691cd6399c0198cc9018604746b48071000e34d42588e5701920314640922721f222fa064c0390066332408e8d69000e34d426180c9242e0622064c0390066332422984550a1a142c72e81b3037100ce0038d35023a35a4075847f007205a47338e6b036205942588c811cae111400d806f01920fd4925803f0d661ad437080330262130c339896a806700e40b28c810066001c69a8047021e1a9c113800c823b054401c40cb82a235a2062c1650071017628a8e66807339ac6ce84b1095e395c73385151cc200e41fb83ef1cda44f472e4039819636742578e670a2a398406e800d044e12c472b80391cd603140038d35023a011c355805d0d861cac0ac841924ba0f2472e83b7244505666ce84af1cce14547308e6b018a032c0038d3521be05648ce8cc90f6a35a2062c0cd017e398466484670189032e2578e6b096212ac72b8d9d1cce14547308c81085a05fc6ce8c0f255a332493186b70e66497472e92b1007a4a8463683051589031660780cb018a02fc70a8c811992437c8e38437088214a2003c0071cd506260b28c808243)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac1178099002e0aac3e5869d0b1600748ae85f1002619a2155cf9b138909b63e287d31db909461bc8371136900663b887c50031083604c890281d703ac117893e81d7083449b8935013213ac075420d8cf208320c9c65b093a168c0c9420d84a224c449f8099041a24ec7db87cb0d3a162c8ae801c841b094449885d50a7e094c49f89350c7e017c2b78ddb041a24ac1bb8ec105662fac3524251927e02642db941d0f723af449a863f26a23edc4958ddb12750456093815a8047008c08a86950191008e0a184f5070e008a125cb2d003908be0ff8695124a03220ffc69503fd059e27783ca8133092c128834f1f2209b40b3835f06c226a449689a306f213ac04c822f0f96457434e93a9003909de25384d084db2494128422f82ce0d7c1b089a3133e26a449683ff06f2429c7a4867f0ede08ba0b3c251069e059a12fc65b0b3509461e7824b869e452a11fc60d047e182a039c26d00e509260b2816b2109091e6688ee682a33b843e087bf0f721c0c38a8efd02a2457a11ac6bb0f960d647238fbd1db9083e7ac869d0031082e2dd824882cf13d404e41618a46144a04fc2ab013e29340b3895702c200fc1058f9a82cf058404f8a4d02ce18fc01f416182c2196c15586390d6228420b3c2ab013e29340b3867b04171f2c34e8ff5135505860b08a4482cf027c52685cf0ba217245208ca10005058601f8167013e2934155816101d5059e27582aa82c30d3c8a58878813f026c5238167148a1a540b0895703b20aac22f820b09ce027c32589ab05da0d84003409f8136291c26e8a410d2a00fc155855d0ade1e243e4878d0efe027a105d05f20b9059e0b08957055613ac04d8a4720ba1f0c3508fd882c305849df8a4482c30aac01f84990e8e29042758fc30ede1f0c04d905d148d03c61e98056802f03c4177816114c60d5400b8a3702ce15a401d853b0262274c0f983c7150e04041c88259214a1f043a58703086209dc54c82b30bb2223c248800c82cf005c51b816101e2042c0b38647154a0bbc5318355156a162c3dc8efd0f7e1d841668c451e2e274c18d825927920434312861d0979059e1b6819a81e3005c51b82cd05de0c9c500855d0aea03c455a4161802e248c51b401793a60bbc10787c10f7e1ee438187151dfa005c531915f045a2ad4614815184b216e41af816105d1005e10787c10e06005c50492cf02a22ad200bd27906ca28dc4e9820f0f821c0c93c8365146e005c0a8c9d305be083c01d815102ce463c50482d504be42bc18f8f7d2145005e4e9820f0f7e1c543dc8efd0f821c0c1778ab5045a005c1058a62845b07d41af825922be2664174420f9dc20bba105c7c10e06054450492d7215e04fe09f820e82cf1f0438181510706282200bc9d3156a07d4177835f0c720b7c105918f09f213341b6816714c60e0c00b8a0882cf0bbc31c931a82a30bbc2dc835f056a4b3c12a8ab5185209da018c167069e00c411684af02a208d412584b101b20384222864701be042c08d83cb06be0d7414f4167806208b42578151046a12c406c80e10c86034c06f806902ce042c9558ef12516082c1234151845a00c42578150849700c411684af0496054634a81df02a22eca125c031095e12c406c80e1175108d60a89230845b042c255819389a2032207ecd731aa6064c672403182721a5409c86430c8e00340b2815102d2059c0f080fd006222a41168235063908b6258810b064608b429d825114be33a410c815b0a162fdc125403181fa07840b3816902a20594255810b001a04e4018864306460d021c9cbf51636297a1a0c4b10a76042c0b28341047a13e426643418a761072191cf7b079d0a4e70b83a51c6900c626f8647046a05d438986030bde3dec2588445030a0f3c18e8317134218b401883c307da33543fa824b82020ddc1e642078c72183a0cfc09d079d03f60b3810b0682081c0b2816903c206940d781b327d212c41498b1501fa067c0068227049648c47bd829300be0f3c09c8603088a18bc1f68cd5175238bc6638e5b1cbe0f2c1918b3e81fb03f42588ef11fad0d061c981e0840f07841c981e102d205940d281af03660754103800d02163dec1e784b1030a114c1da894d000e17dc1a043b58cba0f3c56b8c0317f2496457e4341929a11fc2bc85d908a6061402c8341089e39c4207806a86830db41a0830f0c9a0f0c1df851d0eea3af433f8fb70c7e0ed21e1cc7f1cc6395492c8cc6840f07840b281a5035e12c425582070b3a16842cf85d501060fb41e283c2840f12c40f081b302d2059408584ab040e480491285a7081a10241e1c06b00b1081e2228ba90a760394304859516360e5420e8723053d000632d8207000108a611483c2876f0edc1a941c9a77a0722019d3bd00650d5e9de835687ab4ef45f84013a77a004a1e7d3bd13390f369de8aee82034ef408042eda77a0bb21e5d3bd16690f269de896a87874ef436f43c1a77a1de21dfd3bd0ffd0ee69de89fc876f4ef486143b5a77a43721d6d3bd1de50ea69de8f34874f4ef4784439da77a201a1cdd3bd157d0e669de88ca87174ef45034375a77a26021b5d3bd14050da69de8a5286cf4ef44bc4363a77a28aa1add3bd12910d4e9de8a58869b4ef450d4345a77a262219bd3bd14c10cc69de8aa2865f4ef455b4321a77a2652189d3bd12c50c469de89908613) (ReplayFast.packedGroup 6 0xb2c164812d2026044c4b740c580023fd43dc87c10ea2026c042800704b216e405a80c5002e0e2499d894b1bb6264a062c0b5093a26bc0b089831326405c3db896e8137000404c837313861f2c04d8ff50f723bf47f7409b8c2219fa042c007000225540a881f503e600ec4c74007800202640428695000d021619681ff05cd015e12c8099056a04840f987c50e621ee477e8333075e0b1448840018232015c19682e70001020e08a88ea80af1bcc062400182320cb4062865b0136092c0a382e1064e0b342d1825f05fa41fc18d84a31e3a07cc11c805700020db40bf8245072e0c4415182a1053a3db422780830f9e16bc04281730e0608a44408274828f0464125814704260d6a0a3c1190496376c18880fb01510466189801b0189044e2468407098e15f40a4915b0d661bac924808904f207cc11881fb0566084438f40c581360d141ba824b018a26c405a850f02260ae4141824b068a0dd404d80c5136202d408982b90a1e376c137411384ea03141ba8345049603741ff8c27062640ec1b6837709a21724332835b04460c42062c3c902260c4c26880530152092c1ba863f068a0314188891506b6139434f40c5828e031405a4113868a0dd4125863f06e619fc3e58ed902260b8419382cd021641ec561915d069e3c5c13181bd00be0c4405482590b6a4d3a089c24b27c202a2076c34f09ea067a039c0730e0d03ae2468beb1dda4bb2067c639019d037627481f681ab038406e40cf8132217a060c167057902c604c88fe815303ac13a406780ce052a037c49f00dd00260048c78814f13ac06740a589424982039d0bd046d0156810814e80970cdc1c5835703ae0b6a024c3ff080229d2023cc5306760964147402d97723304171832a804f08ac06082812059006e16a845e8013009c03e830d004e0024016801b00fa011c85e83151689011e0138009005a006c03e82a1160e2d12016c07d0352070401393a10225009e004807d005a009c0d490bc804f00b4024807d1afa009c0e0831f1be9009e0248d7d001200b47958de90746012403e80271be900b6024804b1bf2002403e802d038237d40d48d7d014a2eec1d083a31bda37a4387829b0aae0fa4183402d808e01240168df5177600246be83a31c0a37a42fc8324805b01240238d7d052e00b46f44047960e01f2016c04900fa009e1d5830b1bd900260138009015e01245dd859b00f900260258049004e37e423881b51ac20024811807d008e37d40168d7d03520154053837b02522162016c049004e011c6fa81b51ac200240c5802d00e5029e3ef837d0d1e203a016c02d06de1d1c3ef407383161fa43a3802c80ab000c0d487e907021a3c45840478092009c03e830b1bda2c1c6be83ab1bd20354058402780fa0c5403e830d004d00b60d388b106de21a2013c027014e01f40d48b091689009e00481b5204601f4186920d25b201cc56180470446009c016404780fa4b640768047120a222c05488b0808f011c024804b02321e2444b889d0b92126402a411986fe35ac612812910f503b61d4804900961fa41ce87f10fee203c3f28801058e18e424c863f0b921eaa016c07d25b20c340398ac3001206d401691df05ce05e2016c07d061a00b2054c1290bf501ce0f2823d00e602a4111807d0096166c2ca8c33246630f2039c07d00e60c345a2802781a6009a039c23d01aa0a54161402d852a2d12004c1b5215e01f40ac831500fa05640e091df036a012463980b100d203546f4830b0092358403e80091bda046401680ed19f2080c0398dbe8407149410140b180fa0704013c0b1004e04620acc1b500fa01240ac82f91bea35f418fc3a3074237a46f680d5219d056606981a9016200ac01382d502b10be617c811300f90be606a933c836b01f40da90a2811b02349be42ed87360bcc0fa82e4857b0ab427482da85270a4c72642ab8c3e38e2121c24301c2013a121c2431fa2191c324860c8487077c027424187aa000c1bb830081bf038406f41cf84820cda0e4c1c906a2027a09fc1890486062419383cf231a04fc0e7424b81360c82121c647000d037e06f80d319e104862dc8099042a32d430b8be50dfd026e4928313013607fc121826305c20d6c3408274816b02d41b38099049648dc34a928b000e04841c6424b86ce02644b882ab016a25ec307897304960ddc9a0894285570d9c308863712ea24cc04d915d0aea3bc44bd8967208a13bc26d89770b92026475d40b5855625ec4ac8367057a250c1b7809b0d2a25d405a85b12112253a15ec2ab048625ea155c95906ce02641b9806512e6092e33c836712e2144c31f90170cfe259c3e585b705f107a67db8ee7069503c604c820f00ca1f2c7e940cf8132083c5e940cb928a24544bf408b8b160072011c0eb03b203ac12583790132022c01183b0811703ac125837901321cbc396869d1d7a3b72011c0eb04960de404c8023003a162c3e087b90f8a2e9475e873101163e141d9908b0b161f0c35082e90a3a033c15e87110eba122c38083f51591008e17682ab0cb622bc075824b0046026406582e9007e18fc45284e7007614ec61a81e901e10bb624e82aa84a313d461b424b81d60aac011845f058a076404c82e9137e405c7d491450a26049c12889b5091a40045e6824a85d316dc277868a855703ac04c82ab09d6083c3bb8fd88557)) (q (ReplayFast.packedGroup 6 0x4402a80b4805b191c0a9865d003e166c32180f5069e03e405084d10cba166c03e86470c860004029849f095612a4253805107ce060c02a80771982299419580c3005a08ec13f8af881f3190c7e881e101a245542cb805d0046134425484a7175103d607a84d1095612a425380f901a2455466d8ba9004503e6000811b067e086a07ac00102ea3f4479584470299034e01184e70aca030205fc0e50c95022616e916706a501b61b5821305b9013600f81a6804f007c001400f9bb600ec34a9279017e16e477087c10f721f145d287031dfa1cc406981d5019e32e4026836d22be29a4456878903b607d484783b30abe36f465982bb004e1514036800f04ae089435b8088809b0a9c15f804c81a702fc77087b91dfa00ec34a92d70bb649e406980f5054e0ac4130824e81eb49e41b6838f22be000453481d901e9034e05f803b0d2a4b5c93c80d314d207d46e38d7507560e8493882971b99034e77087b91dfa1efc38a87c10e061a542ed822d22be03e41b68001062e0624057862d0bf2180c148853d153a09a42418022817f00ec34a914f24f20e6c05f830105da1c346ba40bf819e453c17282f324f20c0412c86550076376c1cd82ed05f604cc5c98dbd0aba15142a380bf1b9e034c1538c6f071e4552069c2bf05821f1a05fc5db26e60ac4159813b017d033e0698b0717d20782032c4bb097a0f6432084db05f500ce01182f709060c0c03080650065027e033845e80cb008c17b8483060601c4030c02305de04040c3403f86d640641c54023807e008c11782f4807f00fc04f80cf028642bc117802300c2289431c89f9137e3b8411987c100021c0c0324061807e027c0678143045e02640118365059e4bd41a3902f00c226fc1c8931d06da094c36490be819f08bc0118101019e1f0c35087c10e060194073cfd9000101961178023007e027c04c92831e8a26fc1c8862913f230a465a403f807e08bc0118065065a02640738baf13f204145438101019e041c00c87b90e123f2c7c68be30f324e5c4df931d0c2e160c1448abc820b0194038800081cf0194000838f007e08bc011809900e22a1c0808499019e083c3dc875f1f1a1e642be85870092229c54786410d522e2451240cf845e008c04c83910cd101961178023038a2a1c32d849d00ca168c512406580ca0cb4117817700460714543818504a2049c2ec902303b20b7c31c86bb208e1ddc2d785b10a3a1784545847f01cd0196117802300ca07145434065845e0614019c51304a213d40a092d10371008e0828001019e0de403280330046051c088801b13e9033e082800100ca00cc857933f1bb6050c0a38033020a008c2dc80011442033c5414111813209b435187050b72174484582b504aa4b2c65a87211f8e1f2c13c92630d3a1adc2c586ef2405041600f806481070de40004065813e0dcc01f809f006618fc33f87cb1386020c166845f00ca26e2041c033013e08d431f867f0f96270c4cf4033820a0ab401980010222027c0e482130ed20b4c15b8ddb0552172431e8082822300cc000867902220b4c93c8383215e4d040aa850f18390446019800103b20414156829f06ba091a019c105055a00fc019809f05aa0e147a2829f0b120b4a019c03f0c7e0414156832d06a200cc6ed82a901f60a7a082c2cd08be0a7c1cc82a5056e452c1a78365013e0dcc12c8769032e198c3818765007e18fc24c867f0f961f4c76c8731279a418c33082c9059604b408286d70d32044426083d907ba136c1544105864e0b3408582ff03e600fc16f86cb0d66041404485b5038e14ec2ba84fb097a2c7c598823b24810566060835d002505462978264829f11ac1c3850e829713441cb41498aa6190c6304125824a00020a3c379014d0496818809c8247123427e85c11999048623f860881f30dc48af407f81f201fc0a7411f82aa00d208dc001030643dc5dc4115822a000208cc2e70301045600592430021044e2398bb7077902de2fb80b6819700040a68011072e0a8416840c5973e000205cc2e7079e393205ac0010a1e027605a82ae80c3139c04e8100806b18342b7857912c2192458b81e10062018402e815714e64df401a8ab100f24a2c2868143019101e62898b49072a004c08d40558172176c80f901d01ae01e485186430c8e165c304859501f22d140dd89d5067e0c6c3198054814302845d58d90816b18645cc40118022073400040a98922013a050c125023e048c5c18d1d014233ca04dce7919be06646a640079c9a34cc0cc8cc68003000449280010d2a0312000c0b5000e026c32e80010a760b5427d4001816a000405482d508be032c4a88985040e25f2065c001013218dc2c587b91d7a3edc77381e90c1e032a05ac001000e02644b2865d05aa117c2688983002e125c029890312de457429a898f17f602d2062c0c90153001c49181ff12ca026e4ad809b0f723af4003863f26a23edc44980028137000400380990b16507c4af915d013d02161b98234800f02a404d8085000e00042dc8099059a031430a8637131e117c00b84eb22d642fc05a87b9206a3e34809896e818b026c04282cd08be0314003809b010a005c085800109d63fd43e186a1059a0c9c62281f3042a044c1d185188227176400084eb1fea1f0c35087b91dfa3e343e08703174a0b7c405880f04b202649e687a10c4a) (ReplayFast.packedGroup 6 0x1efc327809d01fa01ec03f8639058e126497988a700f1009e08e80e9004e01bc05a83ec804f03fc5de40159db200440ef80e5004a00d420c818506da06ac0d28027008a032c1b4810b06a600543c48a9b09b5009e0d5836d03aa061401780cb04ce091c1c78026805f0b9c66381d500a605940638c7f005e0a6448482d9048e027a022c04502ca05ac84e404582160b7c0228d13260633ba022c08b008a337c6a681f11a19022e62d8c5f03e2318a022c12b05be011464993031939011616f89390d6e1b3c36d8103064e33f43cf8cea806b17040ef80e503aa005c19b83731fde1f4c39883b305660a2c15a915f07160b6c2ed838f2236182410c818c804b1a74107858b002e507c0118fc114ba0dcc0454011806a06bc0d581b3014a055c0ef818509fa0044912836d09fa008c0b4816f02da090c00684ad0556089c0568c7f1cbe331c66c8489008900460d781ab0366077c0128011001900d60b4816f213a13f4256853b03be039405280a9004605bc0b684e7018200d41e784f91dee00640ba841c806b13f401a824303be039405280a9004605bc27392250c0604441438b408223006414940c189fa129c256853b03be039405280a9004605bc0b684e70222489401a8603089616a44c5801901810446505844a818f09f41e78c7f0532331a054c4fd015103061e78392817b026408840a981ae02a40d681df01ca4534143804f02ea2d02054c0d708a6008c0d681b1014a05a40ab816f02da139c00c80a9015b026408883b7184e073a054ccc519fe31f46988d67017a4854889910c814b05bc7c8405d804604041e6805d04260302049c329031a191c27e85c102721814048911e8033046c0268099002e006402a89031f96189407a8be301c1009601884910486031c24681af0126009405284b2804b17641468025043a39d2049d3770016176425681910b7a3d942b492e501260462052c0a50396074c0b78169015242141c2818500a502962538491015a118423280a9095e12b400680a5078a078c0358216804308bc0104065845e0192019c22f006501861178060823f08bc0a5411b845e0902024c22f0091045611782ec802f08bc00b4113845e0e42080c22f0201044611783c0821f08bc1df4107845e179a082c22f0a2503f611789b481f308bc1cd40f5845e296a077c22f1525038e1178aac81c308bc50240db845e28ba06cc22f072d035e117850a81ab08bc28740d3845e0c22068c22f0605032e1178300818b08bc17d40c3845e0bda05fc22f05e502de11782ee813f08bc172409d845e26a203fc22f13a501ee11789cc80f308bc4ed402d845e2aa2002c02d224200142d9800b04020f3c1738e6a80a70f3c1738d3323ca340201ec2cd26ca2b0a016c00500c6055c000802d01fa018c0028157005a1e2c08a402d8b66166a002c005000216cc0168bb500f62efc06a8138805b00142d9859b013e090c005800524d200f42d980530bb6087c03f822f247249a40f080e101b200c4305823f005a170403c407f8bb601fc08a4053845e0e5c22d856f0c9500f60028fd1007a2ed2002c00500a6124c09c4005800a014e01a8bb4800b08bc89083a7004606148ce849501c6035c0058ea7020213a4277805301020bc49b88c51000a324467285cf0f9e03bc2174081845e008c080837300b9018e3a7800080b7248c0c2805b045e13dc289806304ba0e5c04e88bd2629016e11781850a22020488d80b700b6030c10c818d141502de0628081845e061428880811416455405b4081845e06141cb85db0a220c9c16685c10b46020405f821f0636032c14e82a104922d3c01240c5845e06142888c170187453405fc1850b3502de0ec8b82816b190c88c408b8d3a270c04540a1845e13d49978020813b08bc49183972235020e162826a809b0134041409b8b6e008c8ae8bcc80fb17649a1826f091e017c2b7933d17d501de085819a80bb13bc274833680ab42947998fe080a713bc274833080a30f3c1738e2e805f096412d828e805b0e5c173821f040a2b0a005c65d000e002c91b801f0b36143c08a802f016a014401680b7031d01460ba8124805b197413890df00461764447802d1752058c09f403583be090c05f400b870a002a008c62f0e262532005c0070cba002c34a86430c8e166c2878271002200be8aa8fd124862532008c50f000219740088343067e112c253802f17722f1c9cd8158805f008c05b8aff21be2ffc5ab8ba88023008c2878001029a02dc86f8011175a12c45d440118cba129c25780108017053c003802f001600f40548e44805f001c2ec865d110a053c06d8023005a00bc13b8ba8805f176486f841319e100b62ec83bb022500460bc833d0895002e0a7800701be0782003c65d003e0004003859b02a6002c008802d1fa203440f0824322aa490c018860d12c22c5c9cd856f22da0fb402e84e3005e034c5b5816f095a44dc09b402d803e001c0a9800b002219742cd80c4802300441c18b8c80230cfc1a1928b0cba004401683830296306425584a7252e0032016c10f176900467e891550069002e0a9801f0cba166c0038001022a002c04e8fd122aa047a005c01f0cba166c0a98115000e000493b8194800f054c32e801f0b36191c3218001273600b40088fd103c245549218597001601740aa8157000e056404d40118d2a))) (q (q (ReplayFast.packedGroup 6 0x24173802700560e3c014402b826a023c9b78031030100a61e782e700ba398c70881b303d9009e01a83cf05ce00a401580050012001c00586430bf2180c0ba92b326da00ec011805d07ae006c6e88e6502a2394a00fc00b006a001401080190012007c2fc860302ea4db417383cf00ba392a00fc019003e009601a8009000a190c17383cf0172392c06b8beb00b900861b6811b02ea007e13080ab1fbd006601a800b0216006400f836d02364534622819b0bb62b1c08b812f02be05d4051401f803e0064085803500160014003801b00464574323802100d207f401e8571033606dc08b8a7327d203cc0bd4021821606340068039012211345a3401f800e00240058085066242ac3e58ed90f9a1d8431f8035066e042c14593cd0c4a0b1419384bd097204341ec8319007a0c6c26d838f2695006601a800b0012001c27e8023003e006c00c828a8037198c613876f00360a1200fc36d003b025c03b401ba03203741a94019821600d4004800700160cc404283370c7e42ac3e687cb0ec23b6419393cd095a189425e853b00fd005e19b8c2706a5002e004800b0012007c01184ef013242943dc8ebd002e006c00c4017803e008c2778099214a1ee475e80170012001c855801c803f026400286430126001c004801722ba007c04d80250042376c0ba803317ee016c0308076804b174420f8a5501762972010c017000a0024321800713fe00943e590aa803f00140048643000e0db402680f7004e05d45f54017800a190c00380a7002e013200ecee71f6e27fc6ed8aa08037001c1b98ddb1fa5005e88c8044801f084c1b140098012008c32d849d004202848a28bf70a6a112c04781ef049d002603880090de603b403180008013003c24e800909a20d4a004c6f301da001c22f808300120daa007c6f3000e006c038800106f242ac3e58ed90f9e3f241e7800500ca13d424e815b08be17642088643024e050409e82c5034601ac19a834d0f12010c01b82eb04cd002616e8ddb26820c141a980fb0509001e003801d000a003c04c80650c86005c06b84eb041e1ddc00f915d09fa024c5e68ea51cc6311c720866905ce08ec3dc810b059a168c3d385191f1a2a6c68684fb092e108c06684c9001209ca00fc00f09d6026401181130092429410680550f821ee4077807b01ea18843cb8ccb01c2376c0714007803a0194003401d801e026400e802309de42943e186a1005e005c1068041005a007c07a402d801e083400284ef0132429432185b70bb2013c3dc8efd0f7e1c543e08703001e026403d82590c5600b411680db021601dc1b6838f00ae0382027cfad001d010600e8023001e13bc04c90a50f861a840178017041a1ee47c68001038a404c24b84d101e900be20881d101cd00762e084fd091a1ef49b683d1003a06e400b401d8986002c0078099000a45745e684eb0cd21f04381864317d613f42e0801d01fa03ac12a8175000500760078099000a45745e684eb0cd21f04381864309fa021c00e800f09fa13ac3de83c7147a07cc007809909fa00148ae8bcd0986190c27586690f821c0c043804100022fac3de83d1265e02442e0848d26da013c033806b00fa00bc99e8bfc810f170412c80ea80c707641744005832600140314079801e0e3c1c2806d06a50016002801f019100160c98079010e001408585b314020c9c1668201027231142ba84911e2e2ff45da40878326018e06a806300f301e4121864a810b003c1b68373263e0cda03cc19300f200140f080d501bd01e60ef80e480cf453c0b88ac2808b029c0a380f1008a0132030c38f000100ce03080331eda02c42bf87cb1462333c52e4061946602143c440459e8a0002019c63d0b92026482680b1218d003e01a80450066457407c800f01ae0184087809f019602fc17381150e1a1a046cd8dd301a63f5c8b8918f1686033c9b9404580c200d4087800f017e0b9c02280f922ba00ec29d8575069204048c78ee5095a2224062404580c2027c31d80d1001e02dc24c803501960b1c34080d31bb6031432081e70342008c1e3824c800b035c002400f80f2003c03380c309ea138400081dd028204f409380350196018404f82c708be043c187864302ba0dc40ec82210e4a1c9c77e80c5174a1a84374872d008a146428e819d0766008c20d842908fe025415983390292034a007c067018607740a0813d09ea138424e865b00c2027c01a807908be191c08782d70b360c7408f80bf010e0b9c104800e80f3018401a80c880cf114c010803280cb13d422f8071020a019a030c06101860b3408580d1006a032c1938c4508be02dc06b80bf000a0964019813101f23c5c01e85b500be043435780c480c30184500808b01a601942b780c480cb01e400093b5016e034403080650046082c05f408b80f200049da80b701a20184032802320321dac3b08499114e0e3c0628641171101969da84fd080e12343de8f7707a2229c1f5810680c301e400082cd02160c9c6228061206a30fc03e4061806a032c05f8259017a0c9c068807900024ed405b84990bb2042c01190190b76190c3b6876b00c21c0c3b0847f0c56019403fc10d007901e601a80cb017e096405e8371059a042c0688c4508be07cc05b8499025219dc0fc8ecb0dfe008c2be812304f5011627e90350f7a03e41e38ecf017d00d600d800a805f) (ReplayFast.packedGroup 4 0x8c006811b002e003c0368c2704260e2a007c2db184e0b72006c00f015e1764002864302ea00a4007801509ce00d4003800b08fe124428b800d0eea02cc75e83ad191a19fa007c019006a0b9c00a84fd003200440ba800e80230014004801501ae004403a4015803200d4004800b05ce0f3c00a811b004e136c02f801f01ae2a6c60380b9095618d200fc015006a00641e782e70012007c731807d00b9007e002802700be136c2ea8015003200d4173801f0c8611a401281bf03660884084817c804b00d4005811b079e0b9c002802517ea17e40f5844e804f00d400580150236006400f80050c8e008401180270bb2101c3de826f091a12c4772937d011a070c0a24027806a002c08d8007003200241d6804b0cc61d940108023079e0b9c0c280d707da301c05c806f00d601e402c8fa5021a014a00ac03500320f3c17380050c8e0024003800b02ea009c06b80511c26376c1d689d5073e19fc01080b90f96008c0d78014804f00140ba85db0c8602bc013802997621822013c0050012190c0ba8beb004600d400c83cf05ce191c248800d016600840408ce8804300d40058009000e005c00d82db051603ec197400f8012001c005803502360ee47c587d10d421f2c7ac802300ba005c766800f007d007e00f800b006a001401086470032)) (q (ReplayFast.packedGroup 3 0x176c06a8643141602b414580210b76096408583270b3618ac01e4011800e002c006800106f2002419890ab0fa21a840ec80030bb60014321800f8b8214740ba81208007002400680d5000200d4005800701b2003c01184fd0f3a000c008838b00e60bc2001c001000601cc1b440118012001c0058035001a00041bc800f004613f406a879d07723e2c3e58ed922ba03643b48129069e35ac59480b921d60b14023400f801600d4003800d00020de400480170a02001c004800b006a00340008379002e106406c80d506620e2c0ec90ab04261f4c16d8731003a39e400980ad195d003601a8009000e002c00c801509fa) (q (ReplayFast.packedGroup 2 0xde400185db0012198c3508ddb075a19fc3e58ed903b200440448c27001e008a008c035001a0024001800b000e00041bc801b02ea008c5fb805a801300240058007001a00041bc833121561f4435081d9002211fc28e4011800a000c01a800d1bb600440118007001600041bc8009066242ac3e78703066e) (ReplayFast.packedGroup 0 0x380050c86002c01a800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29761 : (runProg 6 (evenMask 217) (s29761,get4 s29761 0) p29761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h108 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4103,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5280 u107 107),Z905,Z905⟩,⟨(R u53 Z1885 53),Z6554,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2904 120),(R Z7627 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z219 65),Z4294,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1135,Z5681,Z1135,Z1135⟩,⟨Z2031,(R Z6847 u64 64),Z2031,Z2031⟩,⟨(R (R Z3235 u47 47) u64 64),Z7797,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4644,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1339 u122 122),Z6074,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u78 Z2394 78),(R Z7134 u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3530⟩,⟨⟨(R u78 Z703 78),(R Z5027 u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1573,(R Z6338 u47 47),Z1573,Z1573⟩,⟨(R u53 Z2726 53),Z7423,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4143 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z5355,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6614,Z1931,Z1931⟩,⟨(R u57 Z2926 57),(R Z7682 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z307,Z4398,Z307,Z307⟩,⟨Z1172,(R Z5791 u107 107),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6925,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,(R (R Z7841 u47 47) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z557 4),Z4708,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨Z732,(R Z5077 u86 86),Z732,Z732⟩,⟨(R u32 Z1612 32),Z6394,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2745 117),Z7457,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4187 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z5521,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z6666,Z1966,Z1966⟩,⟨(R u57 Z3013 57),(R Z7727 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4492,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1218 120),Z5868,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2215 u47 47),(R Z6989 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3384⟩,⟨⟨(R u78 Z634 78),Z4923,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1484,Z6198,Z1484,Z1484⟩,⟨(R Z2611 u122 122),(R Z7271 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩,⟨⟨Z748,(R Z5140 u86 86),Z748,Z748⟩,⟨(R u65 Z1700 65),(R Z6448 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7502,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4236,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),Z5564,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z6747 u64 64),Z2007,Z2007⟩,⟨Z3175,(R Z7758 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u68 Z378 68),Z4550,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z6014,Z1299,Z1299⟩,⟨Z2345,(R Z7033 u64 64),Z2345,Z2345⟩,Z3441⟩,⟨⟨(R u78 Z687 78),Z4974,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1515 32),Z6278,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2670,(R Z7329 u47 47),Z2670,Z2670⟩,Z3719⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5207,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨(R u117 Z2845 117),(R Z7556 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4116,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z915 u86 86),Z5291,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1903 117),Z6562,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2908 120),Z7634,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4310,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1153,Z5696,Z1153,Z1153⟩,⟨(R u48 Z2041 48),(R Z6871 u47 47),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3258 u123 123),(R Z7807 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4674,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1372 91),Z6094,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2447,(R Z7160 u47 47),Z2447,Z2447⟩,Z3538⟩,⟨⟨Z707,Z5034,Z707,Z707⟩,⟨Z1593,(R Z6348 u64 64),Z1593,Z1593⟩,⟨(R u53 Z2732 53),(R Z7433 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4156 u86 86) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z5368,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1938,(R Z6626 u64 64),Z1938,Z1938⟩,⟨(R u121 Z2939 121),Z7688,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z317,Z4414,Z317,Z317⟩,⟨Z1177,(R Z5806 u107 107),Z1177,Z1177⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6939,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3352,(R Z7851 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4732,Z615,Z615⟩,⟨(R u124 (R u91 Z1429 91) 124),Z6154,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7235 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨Z736,(R Z5087 u86 86),Z736,Z736⟩,⟨(R u32 Z1620 32),Z6406,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2750 117),Z7470,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4198,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5527,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,Z6694,Z1972,Z1972⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7735,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4506,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),Z5966,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2318 u47 47),(R Z7000 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3390⟩,⟨⟨Z641,Z4935,Z641,Z641⟩,⟨Z1497,Z6218,Z1497,Z1497⟩,⟨Z2634,(R Z7280 u47 47),Z2634,Z2634⟩,Z3671⟩,⟨⟨Z752,(R (R Z5160 u86 86) u107 107),Z752,Z752⟩,⟨(R Z1734 u42 42),Z6462,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2817 53),Z7518,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4251,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1079,Z5576,Z1079,Z1079⟩,⟨Z2014,Z6798,Z2014,Z2014⟩,⟨(R Z3182 u64 64),(R Z7766 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4600 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R Z6026 u64 64),Z1310,Z1310⟩,⟨(R u48 Z2350 48),Z7043,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨(R u78 Z691 78),(R Z4993 u107 107),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1545 78),(R Z6290 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u120 Z2693 120),(R Z7361 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3735⟩,⟨⟨(R u65 Z845 65),Z5227,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R Z6522 u47 47),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2891 120),(R Z7575 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4120,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),Z5328,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1911 117),Z6570,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2914 57),Z7648,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4376,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1158,Z5707,Z1158,Z1158⟩,⟨(R u120 Z2066 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u124 Z3291 124),(R Z7822 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z514 u27 27),Z4689,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1379 91),Z6102,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2451 u112 112),Z7181,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3551⟩,⟨⟨Z713,Z5049,Z713,Z713⟩,⟨(R u91 Z1597 91),Z6362,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2737 117),(R Z7441 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z5391,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,(R Z6642 u47 47),Z1945,Z1945⟩,⟨(R u121 Z2943 121),(R Z7696 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z328,Z4419,Z328,Z328⟩,⟨Z1181,Z5823,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6945 u64 64),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3359⟩,⟨⟨(R Z621 u14 14),(R Z4909 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1452,Z6164,Z1452,Z1452⟩,⟨Z2581,Z7248,Z2581,Z2581⟩,Z3619⟩,⟨⟨Z740,(R Z5110 u86 86),Z740,Z740⟩,⟨(R (R u32 Z1629 32) u64 64),Z6418,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7476 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4212,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,Z5537,Z1018,Z1018⟩,⟨Z1976,(R (R Z6705 u47 47) u64 64),Z1976,Z1976⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7740 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4512,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2322,(R Z7013 u47 47),Z2322,Z2322⟩,Z3417⟩,⟨⟨(R u78 Z679 78),Z4946,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1501 32),(R Z6230 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2649,(R Z7290 u47 47),Z2649,Z2649⟩,Z3684⟩,⟨⟨Z756,(R Z5170 u86 86),Z756,Z756⟩,⟨(R u106 Z1743 106),(R Z6482 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2821 53),Z7527,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4266,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R Z5654 u107 107),Z1093,Z1093⟩,⟨Z2022,(R Z6805 u64 64),Z2022,Z2022⟩,⟨(R Z3206 u122 122),(R Z7779 u47 47),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4616 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,Z6038,Z1319,Z1319⟩,⟨(R u106 Z2379 106),(R Z7067 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3493⟩,⟨⟨(R u78 Z695 78),(R Z5003 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1556 32),Z6302,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u120 Z2699 120),(R Z7392 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3741⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z6532 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2895 120),Z7593,(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z948 91),Z5335,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1924,(R Z6598 u64 64),Z1924,Z1924⟩,⟨(R u57 Z2920 57),(R Z7659 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z302,(R Z4388 u107 107),Z302,Z302⟩,⟨Z1164,Z5731,Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z6910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R (R Z7831 u47 47) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4702,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6118,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),Z7195,(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,Z3581⟩,⟨⟨Z722,(R Z5067 u86 86),Z722,Z722⟩,⟨(R u32 Z1607 32),Z6374,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2741 117),Z7449,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4172 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z5406,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z6652 u64 64),Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R Z7709 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z333,Z4482,Z333,Z333⟩,⟨(R u32 Z1193 32),Z5837,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6961,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3376⟩,⟨⟨(R u78 Z629 78),(R Z4915 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1472,Z6178,Z1472,Z1472⟩,⟨Z2602,(R Z7262 u47 47),Z2602,Z2602⟩,Z3635⟩,⟨⟨Z744,(R Z5130 u86 86),Z744,Z744⟩,⟨(R u1 Z1663 1),(R Z6438 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2762 53),(R Z7486 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4223,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5557 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),(R Z6712 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7750,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4534,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5994,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2336,Z7023,Z2336,Z2336⟩,Z3424⟩,⟨⟨(R u78 Z683 78),Z4968,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1507,Z6254,Z1507,Z1507⟩,⟨(R Z2663 u123 123),(R Z7304 u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3691⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5182 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1765,(R Z6490 u64 64),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7538 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4282,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1100,(R Z5674 u107 107),Z1100,Z1100⟩,⟨Z2027,(R Z6836 u47 47),Z2027,Z2027⟩,⟨Z3211,(R Z7791 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,Z6054,Z1331,Z1331⟩,⟨(R u78 Z2384 78),(R Z7104 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3501⟩,⟨⟨(R u78 Z699 78),Z5010,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1563 32),Z6318,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7408 u47 47),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3760⟩,⟨⟨Z887,Z5257,Z887,Z887⟩,⟨(R u4 Z1837 4),Z6540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2900 120),(R Z7615 u47 47),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z911 u86 86),(R Z5283 u107 107),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1888 53),Z6556,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2905 120),(R Z7629 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z225,Z4296,Z225,Z225⟩,⟨Z1141,Z5682,Z1141,Z1141⟩,⟨(R u48 Z2032 48),(R Z6855 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3237 u47 47),(R Z7800 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4646,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1340 u122 122),Z6078,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2441,(R Z7136 u64 64),Z2441,Z2441⟩,Z3531⟩,⟨⟨(R u78 Z704 78),(R Z5028 u107 107),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1590 91),(R Z6340 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2728 53),Z7424,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4146 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),Z5361,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1933,(R Z6618 u47 47),Z1933,Z1933⟩,⟨(R u57 Z2927 57),(R Z7684 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z310,Z4400,Z310,Z310⟩,⟨Z1173,(R Z5794 u107 107),Z1173,Z1173⟩,⟨(R u121 Z2126 121),(R Z6929 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7842 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z560 4),Z4729,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z6138,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7212 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨Z733,(R Z5080 u86 86),Z733,Z733⟩,⟨(R u32 Z1614 32),(R Z6398 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2747 117),(R Z7458 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3809⟩⟩,⟨⟨⟨Z88,(R Z4188 u86 86),Z88,Z88⟩,⟨(R u68 Z1006 68),(R Z5523 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R Z6670 u64 64),Z1968,Z1968⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7728,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4494,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5954,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2295,(R Z6991 u64 64),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u78 Z635 78),Z4926,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,Z6202,Z1485,Z1485⟩,⟨Z2613,(R Z7275 u47 47),Z2613,Z2613⟩,Z3644⟩,⟨⟨Z749,(R Z5142 u86 86),Z749,Z749⟩,⟨(R u65 Z1703 65),Z6450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2784 117),(R Z7509 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z5565,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,(R Z6761 u47 47),Z2008,Z2008⟩,⟨(R Z3179 u64 64),(R Z7763 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4552,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,(R Z6018 u47 47),Z1300,Z1300⟩,⟨Z2346,(R Z7034 u47 47),Z2346,Z2346⟩,Z3443⟩,⟨⟨(R u78 Z688 78),Z4977,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1518,(R Z6282 u47 47),Z1518,Z1518⟩,⟨(R Z2689 u56 56),(R Z7342 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3721⟩,⟨⟨(R u1 Z814 1),Z5223,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨(R u117 Z2846 117),(R Z7561 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4117,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),Z5301,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1905 117),Z6564,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2909 120),(R Z7640 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z253 u14 14),Z4311,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1155,Z5697,Z1155,Z1155⟩,⟨(R Z2053 u56 56),(R Z6873 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3259 u123 123),(R Z7812 u47 47),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4676,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1373 91),(R Z6098 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7162 u64 64),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3539⟩,⟨⟨Z708,Z5042,Z708,Z708⟩,⟨Z1594,Z6350,Z1594,Z1594⟩,⟨(R u53 Z2734 53),Z7434,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4158 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z5371,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,(R Z6628 u64 64),Z1939,Z1939⟩,⟨(R u121 Z2940 121),Z7691,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z321,Z4416,Z321,Z321⟩,⟨Z1178,(R Z5809 u107 107),Z1178,Z1178⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6942,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3353,(R (R Z7852 u47 47) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z4904 u86 86),Z618,Z618⟩,⟨(R u124 Z1435 124),(R Z6158 u47 47),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2560,(R Z7237 u64 64),Z2560,Z2560⟩,Z3613⟩,⟨⟨Z737,(R Z5103 u86 86),Z737,Z737⟩,⟨(R u32 Z1623 32),Z6410,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2751 117),(R Z7471 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4200,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5530,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z6698 u64 64),Z1973,Z1973⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7737,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4507,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),Z5970,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2319 u47 47),Z7005,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3412⟩,⟨⟨Z644,Z4936,Z644,Z644⟩,⟨Z1498,(R Z6222 u47 47),Z1498,Z1498⟩,⟨Z2635,(R Z7282 u64 64),Z2635,Z2635⟩,Z3675⟩,⟨⟨Z753,(R (R Z5163 u86 86) u107 107),Z753,Z753⟩,⟨Z1735,Z6466,Z1735,Z1735⟩,⟨(R u53 Z2818 53),(R Z7521 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z4252,(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1087,Z5579,Z1087,Z1087⟩,⟨Z2016,Z6800,Z2016,Z2016⟩,⟨Z3183,(R (R Z7767 u47 47) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z398 1),(R Z4602 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R Z6028 u64 64),Z1313,Z1313⟩,⟨(R u48 Z2351 48),(R Z7050 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨(R u78 Z692 78),Z4994,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6292 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u124 Z2694 124),(R Z7367 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3737⟩,⟨⟨(R u65 Z849 65),Z5229,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6524 u47 47),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2892 120),(R Z7577 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4122 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z5329,Z940,Z940⟩,⟨(R u117 Z1913 117),Z6578,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2916 57),(R Z7649 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4378,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1160,(R Z5724 u107 107),Z1160,Z1160⟩,⟨(R u120 Z2072 120),(R Z6898 u47 47),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z3292 120),(R Z7827 u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z515,Z4690,Z515,Z515⟩,⟨(R u91 Z1381 91),Z6106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7185 u47 47),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3563⟩,⟨⟨Z716,Z5050,Z716,Z716⟩,⟨(R u91 Z1598 91),Z6364,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 Z2738 117),(R Z7443 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4168 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z5392,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,(R Z6644 u47 47),Z1948,Z1948⟩,⟨(R u121 Z2944 121),Z7699,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z329,Z4420,Z329,Z329⟩,⟨Z1182,Z5826,Z1182,Z1182⟩,⟨(R (R u106 Z2187 106) u122 122),Z6949,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3372⟩,⟨⟨(R u78 Z626 78),(R Z4910 u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1469,(R Z6166 u64 64),Z1469,Z1469⟩,⟨Z2582,(R Z7254 u47 47),Z2582,Z2582⟩,Z3620⟩,⟨⟨Z741,(R Z5113 u86 86),Z741,Z741⟩,⟨(R (R u32 Z1630 32) u64 64),Z6422,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2759 53),(R Z7478 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4218 u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z5540,Z1023,Z1023⟩,⟨Z1977,(R (R Z6706 u47 47) u64 64),Z1977,Z1977⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7744,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4520 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z5986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,(R Z7015 u64 64),Z2325,Z2325⟩,Z3418⟩,⟨⟨(R u78 Z680 78),Z4950,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1502 32),Z6234,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2658,(R (R Z7291 u47 47) u64 64),Z2658,Z2658⟩,Z3686⟩,⟨⟨Z757,(R Z5171 u86 86),Z757,Z757⟩,⟨(R u106 Z1746 106),(R Z6484 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2822 53),(R Z7528 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4268,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1095,Z5655,Z1095,Z1095⟩,⟨Z2024,(R Z6815 u47 47),Z2024,Z2024⟩,⟨(R Z3207 u122 122),(R Z7781 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4618 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,Z6042,Z1325,Z1325⟩,⟨(R u106 Z2380 106),(R Z7079 u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3495⟩,⟨⟨(R u78 Z696 78),Z5004,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1557 32),Z6306,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u124 Z2701 124),(R (R Z7396 u47 47) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3756⟩,⟨⟨Z864,(R Z5249 u107 107),Z864,Z864⟩,⟨(R u4 Z1828 4),Z6534,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2897 120),(R Z7596 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5338,Z950,Z950⟩,⟨Z1926,(R Z6600 u64 64),Z1926,Z1926⟩,⟨(R u57 Z2921 57),(R Z7666 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z303,Z4390,Z303,Z303⟩,⟨Z1165,Z5741,Z1165,Z1165⟩,⟨(R u57 Z2099 57),Z6913,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,(R Z7837 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z548 4),Z4704,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6122,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7198,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3585⟩,⟨⟨(R Z728 u47 47),(R Z5071 u86 86),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1608 32),Z6378,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2742 117),(R Z7450 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4182 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z5407,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,Z6658,Z1961,Z1961⟩,⟨(R u57 Z2955 57),(R Z7715 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z334,Z4484,Z334,Z334⟩,⟨(R u32 Z1196 32),Z5855,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6968 u47 47),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3378⟩,⟨⟨(R u78 Z631 78),(R Z4916 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,Z6182,Z1473,Z1473⟩,⟨(R Z2607 u122 122),(R Z7264 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3637⟩,⟨⟨Z745,(R Z5132 u86 86),Z745,Z745⟩,⟨(R u65 Z1689 65),(R Z6440 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2763 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4224,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5558 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),(R Z6728 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7751 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4536,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,(R Z7024 u47 47),Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u78 Z684 78),(R Z4970 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1509,Z6262,Z1509,Z1509⟩,⟨(R Z2665 u123 123),Z7305,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3692⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5186 u86 86),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1770,(R Z6492 u64 64),Z1770,Z1770⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7545 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z4050 u86 86)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4283,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1101,(R Z5675 u107 107),Z1101,Z1101⟩,⟨Z2028,(R Z6838 u64 64),Z2028,Z2028⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7793 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z436,Z4630,Z436,Z436⟩,⟨(R Z1336 u122 122),Z6058,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2391 106),(R Z7117 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3503⟩,⟨⟨(R u78 Z700 78),Z5011,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1567,Z6322,Z1567,Z1567⟩,⟨(R u53 Z2721 53),(R Z7410 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩,⟨⟨Z888,Z5263,Z888,Z888⟩,⟨Z1871,Z6542,Z1871,Z1871⟩,⟨(R u120 Z2901 120),(R Z7617 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4114,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z913 u86 86),(R Z5284 u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1891 53),(R Z6558 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2906 120),(R (R Z7631 u47 47) u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z228,Z4306,Z228,Z228⟩,⟨Z1146,Z5685,Z1146,Z1146⟩,⟨(R u48 Z2035 48),(R Z6860 u47 47),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3247,Z7801,Z3247,Z3247⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4647,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1368 91),Z6086,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2442,(R Z7142 u47 47),Z2442,Z2442⟩,Z3534⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R u91 Z1591 91),Z6342,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2729 53),Z7425,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4148 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z5362,Z966,Z966⟩,⟨Z1935,(R Z6620 u47 47),Z1935,Z1935⟩,⟨(R u57 Z2928 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,Z4402,Z315,Z315⟩,⟨Z1174,(R Z5795 u107 107),Z1174,Z1174⟩,⟨(R u121 Z2128 121),(R Z6931 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z7849 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z563 4),Z4730,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z6142,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7214 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨Z734,(R Z5082 u86 86),Z734,Z734⟩,⟨(R u32 Z1617 32),(R Z6400 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2748 117),(R Z7460 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4190,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5524,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R Z6672 u64 64),Z1970,Z1970⟩,⟨(R u124 Z3096 124),(R (R Z7731 u47 47) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4496,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z5958,Z1235,Z1235⟩,⟨Z2304,Z6992,Z2304,Z2304⟩,Z3386⟩,⟨⟨Z637,(R Z4928 u107 107),Z637,Z637⟩,⟨Z1495,Z6206,Z1495,Z1495⟩,⟨Z2620,(R Z7277 u64 64),Z2620,Z2620⟩,Z3647⟩,⟨⟨Z750,(R (R Z5157 u86 86) u107 107),Z750,Z750⟩,⟨Z1706,Z6454,Z1706,Z1706⟩,⟨(R u117 Z2785 117),(R Z7511 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4248,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z5572,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,(R Z6763 u64 64),Z2010,Z2010⟩,⟨(R Z3180 u64 64),Z7764,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨Z1302,(R Z6020 u47 47),Z1302,Z1302⟩,⟨Z2347,(R (R Z7035 u47 47) u64 64),Z2347,Z2347⟩,Z3445⟩,⟨⟨(R u78 Z689 78),Z4978,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),(R Z6284 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7350 u47 47),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3722⟩,⟨⟨(R u65 Z840 65),Z5224,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6510,Z1803,Z1803⟩,⟨(R u117 Z2847 117),Z7562,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5302,Z917,Z917⟩,⟨(R u117 Z1907 117),(R Z6566 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2910 120),(R Z7642 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z254 u14 14),Z4312,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1156,Z5700,Z1156,Z1156⟩,⟨(R u120 Z2059 120),(R Z6878 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3260 u123 123),(R Z7814 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨(R u91 Z1375 91),(R Z6099 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7167 u47 47),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3540⟩,⟨⟨Z710,Z5045,Z710,Z710⟩,⟨Z1595,Z6354,Z1595,Z1595⟩,⟨(R u53 Z2735 53),Z7435,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4160 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z5388 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z6630,Z1942,Z1942⟩,⟨(R u121 Z2941 121),Z7693,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z322,Z4417,Z322,Z322⟩,⟨Z1179,(R Z5810 u107 107),Z1179,Z1179⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6943 u47 47),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3355⟩,⟨⟨Z619,(R Z4905 u86 86),Z619,Z619⟩,⟨Z1447,(R Z6160 u47 47),Z1447,Z1447⟩,⟨Z2572,(R Z7245 u47 47),Z2572,Z2572⟩,Z3614⟩,⟨⟨Z738,(R Z5107 u86 86),Z738,Z738⟩,⟨(R u32 Z1627 32),Z6412,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u117 Z2752 117),(R Z7473 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4206,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5531,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z6700 u64 64),Z1974,Z1974⟩,⟨Z3105,(R Z7738 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z352 4),Z4508,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5974,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2320,(R Z7006 u47 47),Z2320,Z2320⟩,Z3413⟩,⟨⟨Z645,Z4938,Z645,Z645⟩,⟨Z1499,(R Z6224 u47 47),Z1499,Z1499⟩,⟨Z2639,(R Z7287 u47 47),Z2639,Z2639⟩,Z3677⟩,⟨⟨Z754,(R (R Z5164 u86 86) u107 107),Z754,Z754⟩,⟨(R Z1736 u42 42),Z6470,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2819 53),Z7522,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4258,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z5580,Z1088,Z1088⟩,⟨Z2020,Z6802,Z2020,Z2020⟩,⟨Z3200,(R Z7768 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z415 65),(R Z4604 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1315,Z6030,Z1315,Z1315⟩,⟨Z2356,(R Z7052 u64 64),Z2356,Z2356⟩,Z3489⟩,⟨⟨(R u78 Z693 78),Z5000,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,Z6294,Z1553,Z1553⟩,⟨Z2696,(R Z7369 u64 64),Z2696,Z2696⟩,Z3738⟩,⟨⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6526,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 Z2893 120),(R Z7585 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4126 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z5332,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1914 117),(R Z6590 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2917 57),(R Z7651 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z281,Z4380,Z281,Z281⟩,⟨Z1161,Z5726,Z1161,Z1161⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6900 u64 64),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7829 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z517 u27 27),Z4691,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),Z6110,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2469 48),(R Z7187 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3566⟩,⟨⟨Z717,Z5056,Z717,Z717⟩,⟨Z1599,Z6366,Z1599,Z1599⟩,⟨(R u117 Z2739 117),Z7444,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5395,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,Z6646,Z1951,Z1951⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7702 u47 47),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z330,Z4472,Z330,Z330⟩,⟨(R u32 Z1184 32),Z5827,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2204,(R Z6956 u47 47),Z2204,Z2204⟩,Z3373⟩,⟨⟨(R u78 Z627 78),(R (R Z4912 u86 86) u107 107),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1470,Z6170,Z1470,Z1470⟩,⟨Z2585,(R Z7256 u64 64),Z2585,Z2585⟩,Z3632⟩,⟨⟨Z742,(R Z5114 u86 86),Z742,Z742⟩,⟨(R (R u32 Z1631 32) u64 64),Z6426,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2760 53),(R Z7483 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4220 u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R Z5551 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R (R Z6708 u47 47) u64 64),Z1984,Z1984⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7745 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4524,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5990,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2330,(R Z7019 u47 47),Z2330,Z2330⟩,Z3420⟩,⟨⟨(R u78 Z681 78),Z4951,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),Z6238,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2660 u123 123),Z7294,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3689⟩,⟨⟨Z758,(R Z5178 u86 86),Z758,Z758⟩,⟨(R u106 Z1755 106),Z6486,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7530 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3910⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4272,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1096,Z5662,Z1096,Z1096⟩,⟨Z2025,(R Z6826 u47 47),Z2025,Z2025⟩,⟨Z3208,(R Z7784 u47 47),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z428 65),(R Z4620 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z6046,Z1326,Z1326⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7081 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3498⟩,⟨⟨(R u78 Z697 78),Z5006,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1561 32),Z6310,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7401,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3758⟩,⟨⟨Z882,Z5250,Z882,Z882⟩,⟨(R u4 Z1831 4),Z6536,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2898 120),(R Z7602 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z952 91),Z5339,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1928,Z6602,Z1928,Z1928⟩,⟨(R u57 Z2922 57),(R Z7672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z304,Z4391,Z304,Z304⟩,⟨Z1166,Z5742,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6914 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3331,(R Z7839 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),Z4706,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6126,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R Z7199 u47 47),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64)⟩,Z3586⟩,⟨⟨(R Z729 u47 47),(R Z5074 u86 86),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1609 32),Z6386,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2743 117),(R Z7452 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4184 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5411,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z6662 u47 47),Z1963,Z1963⟩,⟨(R u57 Z3010 57),(R Z7720 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4490,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1205 u56 56),Z5856,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6970 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3380⟩,⟨⟨(R u78 Z632 78),(R Z4919 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,Z6186,Z1474,Z1474⟩,⟨(R Z2608 u122 122),Z7268,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3639⟩,⟨⟨Z746,(R Z5136 u86 86),Z746,Z746⟩,⟨(R u65 Z1692 65),Z6442,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7491,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4230,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z5560,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,(R Z6730 u64 64),Z2004,Z2004⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4546,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2342,(R Z7026 u64 64),Z2342,Z2342⟩,Z3427⟩,⟨⟨(R u78 Z685 78),Z4971,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1511 32),Z6266,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2666,(R Z7306 u64 64),Z2666,Z2666⟩,Z3696⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5192 u86 86),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1779,Z6494,Z1779,Z1779⟩,⟨(R u117 Z2843 117),(R Z7549 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4284,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R Z5678 u107 107),Z1129,Z1129⟩,⟨Z2029,Z6839,Z2029,Z2029⟩,⟨(R Z3233 u64 64),(R (R Z7795 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,Z4632,Z440,Z440⟩,⟨(R Z1337 u122 122),Z6064,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7125 u47 47),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3505⟩,⟨⟨(R u78 Z701 78),(R Z5023 u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1568,Z6326,Z1568,Z1568⟩,⟨(R u53 Z2724 53),(R Z7420 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩,⟨⟨Z892,Z5266,Z892,Z892⟩,⟨(R u53 Z1874 53),Z6544,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2902 120),(R Z7620 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4115,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5290,Z914,Z914⟩,⟨(R u117 Z1900 117),(R Z6560 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2907 120),Z7633,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4308,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1151,Z5686,Z1151,Z1151⟩,⟨(R u48 Z2039 48),(R Z6862 u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3257,(R Z7805 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z472 78),Z4648,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),(R Z6090 u47 47),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2443,(R Z7144 u64 64),Z2443,Z2443⟩,Z3536⟩,⟨⟨Z706,Z5031,Z706,Z706⟩,⟨(R u91 Z1592 91),(R Z6346 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2731 53),(R Z7431 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u86 86) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5365,Z970,Z970⟩,⟨Z1937,Z6622,Z1937,Z1937⟩,⟨(R u57 Z2929 57),(R Z7687 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z316,Z4404,Z316,Z316⟩,⟨Z1176,(R Z5805 u107 107),Z1176,Z1176⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6933,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3351,(R (R Z7850 u47 47) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4731,Z599,Z599⟩,⟨(R u124 (R u91 Z1424 91) 124),Z6146,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7224 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨Z735,(R Z5086 u86 86),Z735,Z735⟩,⟨(R u32 Z1618 32),Z6402,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2749 117),Z7464,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4192,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5526,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R Z6692 u47 47),Z1971,Z1971⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7733,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4505,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u47 47),(R Z6998 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3388⟩,⟨⟨Z639,Z4929,Z639,Z639⟩,⟨Z1496,Z6210,Z1496,Z1496⟩,⟨Z2623,Z7279,Z2623,Z2623⟩,Z3651⟩,⟨⟨Z751,(R (R Z5159 u86 86) u107 107),Z751,Z751⟩,⟨Z1712,Z6458,Z1712,Z1712⟩,⟨(R u117 Z2787 117),Z7512,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4250,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1070 u86 86),Z5575,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2012,(R Z6792 u64 64),Z2012,Z2012⟩,⟨(R Z3181 u64 64),(R Z7765 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,Z6022,Z1305,Z1305⟩,⟨Z2348,(R Z7036 u64 64),Z2348,Z2348⟩,Z3446⟩,⟨⟨(R u78 Z690 78),Z4991,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),Z6286,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7353,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5226 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6518,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2848 117),(R Z7563 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4119,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,Z5312,Z924,Z924⟩,⟨(R u117 Z1909 117),(R Z6568 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2911 120),Z7643,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u78 Z263 78),Z4374,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1157,Z5701,Z1157,Z1157⟩,⟨Z2060,(R Z6880 u64 64),Z2060,Z2060⟩,⟨(R Z3263 u123 123),Z7819,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z500,Z4688,Z500,Z500⟩,⟨(R u91 Z1378 91),(R Z6100 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7169 u64 64),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3543⟩,⟨⟨Z711,Z5046,Z711,Z711⟩,⟨(R u91 Z1596 91),Z6358,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2736 53),Z7438,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4166 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5389 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1944,Z6638,Z1944,Z1944⟩,⟨(R u121 Z2942 121),(R Z7694 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z327,Z4418,Z327,Z327⟩,⟨Z1180,(R Z5816 u107 107),Z1180,Z1180⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6944,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3357⟩,⟨⟨(R Z620 u14 14),(R Z4907 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1450,Z6162,Z1450,Z1450⟩,⟨Z2576,(R Z7247 u64 64),Z2576,Z2576⟩,Z3615⟩,⟨⟨Z739,(R Z5109 u86 86),Z739,Z739⟩,⟨(R (R u32 Z1628 32) u64 64),Z6414,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2753,Z7475,Z2753,Z2753⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4210,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5534,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R Z6702 u47 47),Z1975,Z1975⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7739,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4510,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u47 47),Z7012,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3415⟩,⟨⟨Z651,Z4941,Z651,Z651⟩,⟨Z1500,Z6226,Z1500,Z1500⟩,⟨Z2645,(R Z7289 u64 64),Z2645,Z2645⟩,Z3682⟩,⟨⟨Z755,(R Z5166 u86 86),Z755,Z755⟩,⟨(R Z1738 u42 42),Z6478,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2820 53),Z7524,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4260,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,Z5586,Z1090,Z1090⟩,⟨Z2021,(R Z6803 u47 47),Z2021,Z2021⟩,⟨(R Z3205 u122 122),(R Z7775 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4614 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,Z6034,Z1316,Z1316⟩,⟨(R u48 Z2362 48),(R Z7065 u47 47),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491⟩,⟨⟨(R u78 Z694 78),Z5001,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1555 32),Z6298,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7382 u64 64),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3739⟩,⟨⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z6530 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2894 120),(R Z7587 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z945 91),Z5334,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1917 117),(R Z6592 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2918 57),(R Z7657 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z301,(R Z4387 u107 107),Z301,Z301⟩,⟨Z1163,Z5730,Z1163,Z1163⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7830 u47 47),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u91 Z531 91),Z4692,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6114,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),Z7189,(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,Z3568⟩,⟨⟨Z719,(R Z5059 u86 86),Z719,Z719⟩,⟨(R Z1603 u96 96),Z6370,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2740 117),Z7447,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4171 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5396,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z6650 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2951 57),(R Z7704 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z332,(R Z4480 u107 107),Z332,Z332⟩,⟨(R u32 Z1190 32),Z5830,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2209,(R Z6958 u64 64),Z2209,Z2209⟩,Z3375⟩,⟨⟨(R u78 Z628 78),(R Z4913 u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1471,Z6174,Z1471,Z1471⟩,⟨Z2599,Z7261,Z2599,Z2599⟩,Z3633⟩,⟨⟨Z743,(R (R Z5129 u86 86) u107 107),Z743,Z743⟩,⟨Z1659,Z6434,Z1659,Z1659⟩,⟨(R u53 Z2761 53),(R Z7485 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4222,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R Z5554 u107 107),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1990,(R Z6710 u64 64),Z1990,Z1990⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7747 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4532,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5992,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2334,(R Z7021 u64 64),Z2334,Z2334⟩,Z3422⟩,⟨⟨(R u78 Z682 78),Z4967,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1505,Z6246,Z1505,Z1505⟩,⟨(R Z2661 u123 123),Z7300,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3690⟩,⟨⟨(R u48 Z765 48),(R Z5181 u86 86),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1761 u100 100),(R Z6489 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7536 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3926⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4280 u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1098,(R Z5672 u107 107),Z1098,Z1098⟩,⟨Z2026,(R Z6828 u64 64),Z2026,Z2026⟩,⟨(R Z3209 u122 122),(R Z7786 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4626,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z6050,Z1328,Z1328⟩,⟨(R u78 Z2383 78),(R Z7094 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3500⟩,⟨⟨(R u78 Z698 78),Z5007,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1562 32),Z6314,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u124 Z2707 124),Z7402,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3759⟩,⟨⟨Z885,Z5256,Z885,Z885⟩,⟨(R u4 Z1834 4),Z6538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2899 120),(R Z7604 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z5354 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1929,Z6606,Z1929,Z1929⟩,⟨(R u57 Z2925 57),(R Z7677 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z306,Z4392,Z306,Z306⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6916 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,(R Z7840 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z554 4),Z4707,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6128,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7200,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨(R Z730 u47 47),(R Z5076 u86 86),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1611 32),(R Z6390 u47 47),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2744 117),Z7455,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z5417,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,(R Z6664 u47 47),Z1965,Z1965⟩,⟨(R u57 Z3011 57),(R Z7722 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4491,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1215 120),Z5862,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6981 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3382⟩,⟨⟨(R u78 Z633 78),(R Z4920 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,Z6190,Z1476,Z1476⟩,⟨(R Z2610 u122 122),(R Z7269 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3641⟩,⟨⟨Z747,(R Z5137 u86 86),Z747,Z747⟩,⟨(R u65 Z1698 65),(R Z6446 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7498 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4234,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),Z5561,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2005,(R Z6745 u47 47),Z2005,Z2005⟩,⟨Z3158,(R Z7756 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z377 68),Z4548,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨Z2344,(R Z7031 u47 47),Z2344,Z2344⟩,Z3428⟩,⟨⟨(R u78 Z686 78),Z4973,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1513 32),Z6270,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2669,(R Z7317 u47 47),Z2669,Z2669⟩,Z3718⟩,⟨⟨(R u78 Z786 78),Z5194,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨(R u117 Z2844 117),(R Z7554 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R Z5679 u107 107),Z1132,Z1132⟩,⟨Z2030,(R Z6845 u47 47),Z2030,Z2030⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7796 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4642,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1338 u122 122),Z6070,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7128,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3527⟩,⟨⟨(R u78 Z702 78),(R Z5024 u107 107),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1569,Z6334,Z1569,Z1569⟩,⟨(R u53 Z2725 53),(R Z7422 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨Z899,(R Z5277 u107 107),Z899,Z899⟩,⟨(R u53 Z1879 53),Z6546,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2903 120),(R Z7622 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29761 ok29761)
