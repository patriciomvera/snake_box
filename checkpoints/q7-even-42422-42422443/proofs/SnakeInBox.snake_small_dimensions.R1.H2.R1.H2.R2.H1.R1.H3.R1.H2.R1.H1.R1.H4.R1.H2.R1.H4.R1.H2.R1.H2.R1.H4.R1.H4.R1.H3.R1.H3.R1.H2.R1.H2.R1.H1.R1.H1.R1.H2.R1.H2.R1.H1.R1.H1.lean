import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18441 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 124809066528794) (lf 155659) (lf 155659)) (node (lf 31339638464533) (lf 1153029268558086192) (lf 31339638464533) (lf 31339638464533)) (lf 9224362949183415074970) (lf 3350935)) (node (node (lf 9731956877) (lf 1022431477776384068) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 7674737355146901635140) (lf 8389107771) (lf 8389107771)) (lf 1859787) (lf 3473791)) (node (node (lf 120409073868939) (lf 6789077440436839301140) (lf 120409073868939) (lf 120409073868939)) (lf 13490512069) (lf 2007267) (lf 7527082324569524437036)) (node (node (lf 15637749925) (lf 828750296393383968) (lf 15637749925) (lf 15637749925)) (lf 5436465229) (lf 9408965512754617893054) (lf 8043699252721969889338))) (node (node (node (lf 1384593) (lf 1022408385884373028) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855638) (lf 120958627577912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 139652943790286) (lf 3391835)) (node (node (lf 10403094675) (lf 127558584336488) (lf 10403094675) (lf 10403094675)) (node (lf 139650796044470) (lf 1153049062854688862) (lf 139650796044470) (lf 139650796044470)) (lf 16175177933) (lf 1785946)) (node (node (lf 120957017686156) (lf 8191183112428646236180) (lf 120957017686156) (lf 120957017686156)) (lf 5302214667) (lf 974951) (lf 8486484153190006341676)) (node (node (lf 33538393350157) (lf 972881983854592032) (lf 33538393350157) (lf 33538393350157)) (lf 1080978823360086160) (lf 3326217) (lf 9372026966613175435342))) (node (node (node (lf 13624270987) (lf 124809066627110) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 140751985377336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266394278) (lf 3391851)) (node (node (lf 1252030384833749010) (lf 828739301277106188) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 4765294659) (lf 16040911055) (lf 113261912113206)) (node (node (lf 99517413531813) (lf 1153022669743390742) (lf 99517413531813) (lf 99517413531813)) (lf 114912724082829) (lf 1040507) (lf 138552290541646)) (node (node (lf 1062946280693858444) (lf 1153043561135718432) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14967054535) (lf 3293461) (lf 1022421578413490188))) (node (node (node (lf 1216014781417381898) (lf 124809066774584) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 101716906541208) (lf 14765719612) (lf 101716906541208) (lf 101716906541208)) (lf 1080992019110232232) (lf 3473785)) (node (node (lf 14563877015) (lf 7674674275065304383502) (lf 14563877015) (lf 14563877015)) (lf 1468216364308684866) (lf 141303419314385) (lf 119860592590926)) (node (node (lf 1384489) (lf 738678303845810208) (lf 1384489) (lf 1384489)) (lf 52232104501263) (lf 1153060609606910172) (lf 7600977391653600460852)) (node (node (lf 3959857203) (lf 828759092486406192) (lf 3959857203) (lf 3959857203)) (lf 1108007568218308758) (lf 3227943) (lf 1022421578950361108)))) (node (node (node (node (lf 1161964990027153418) (lf 1022413883174158368) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 101716973625493) (lf 1153035865627951152) (lf 101716973625493) (lf 101716973625493)) (lf 16980353243) (lf 3162439)) (node (node (lf 10805715085) (lf 1044959921273897028) (lf 10805715085) (lf 10805715085)) (node (lf 4094074925) (lf 1153035867104346182) (lf 4094074925) (lf 4094074925)) (lf 9224444023323630321834) (lf 102266124582956)) (node (node (lf 14832378011) (lf 720657308266528788) (lf 14832378011) (lf 14832378011)) (lf 14027399365) (lf 2023635) (lf 8855247897879028072492)) (node (node (lf 8560118009301034123428) (lf 990893083829141536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7583965257) (lf 17249059056) (lf 9371873833230728282170))) (node (node (node (lf 1646761) (lf 1022424878559035428) (lf 1646761) (lf 1646761)) (node (lf 105015777091735) (lf 7674701319752812838968) (lf 105015777091735) (lf 105015777091735)) (lf 23622975520) (lf 3539291)) (node (node (lf 12013723795) (lf 5903597691702104670220) (lf 12013723795) (lf 12013723795)) (lf 4228358193) (lf 15906480301) (lf 2080894)) (node (node (lf 10805772432) (lf 140747420958740) (lf 10805772432) (lf 10805772432)) (lf 13758980235) (lf 17114783975) (lf 112162266251316)) (node (node (lf 90673421238057828838834188) (lf 972885282389524512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 679955) (lf 3260685) (lf 9372026973210245202010))) (node (node (node (lf 1155085) (lf 1022418282294476848) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 1153043562746331192) (lf 3825655861) (lf 3825655861)) (lf 860263) (lf 3441009)) (node (node (lf 12282159251) (lf 1153035863212032012) (lf 12282159251) (lf 12282159251)) (lf 13624729795) (lf 13577312605488510992464) (lf 138550679928886)) (node (node (lf 98967590576290) (lf 990906277297782806) (lf 98967590576290) (lf 98967590576290)) (lf 130306155323533) (lf 2089211) (lf 131956831289446)) (node (node (lf 7583703081) (lf 1153018272636338212) (lf 7583703081) (lf 7583703081)) (lf 14564253847) (lf 3277079) (lf 124809334849548))) (node (node (node (lf 113259362508938) (lf 140749837393976) (lf 113259362508938) (lf 113259362508938)) (node (lf 94905178124558541550665754) (lf 127558113624124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 892971) (lf 3219847)) (node (node (lf 12416458905) (lf 140747018305550) (lf 12416458905) (lf 12416458905)) (lf 13893165251) (lf 9445818464107210014928) (lf 131956025983066)) (node (node (lf 7046766631) (lf 6789149504627947126816) (lf 7046766631) (lf 7046766631)) (lf 122609573945543) (lf 14093884496544902529118) (lf 8486430114392524308532)) (node (node (lf 12282405043) (lf 990893084902883376) (lf 12282405043) (lf 12282405043)) (lf 12765696389844703002698) (lf 3522861) (lf 124809334915092)))) (node (node (node (node (lf 1597587) (lf 1022424878290599968) (lf 1597587) (lf 1597587)) (node (lf 1098979476296319124) (lf 999920075367235632) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6376087631) (lf 3490125)) (node (node (lf 14027071633) (lf 124809066971216) (lf 14027071633) (lf 14027071633)) (node (lf 11658900734477227950124) (lf 1044956073788506192) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7584194605) (lf 131952938975276)) (node (node (lf 14832378005) (lf 6493992585651732906004) (lf 14832378005) (lf 14832378005)) (lf 15638077641) (lf 1859795) (lf 7600977387255553949740)) (node (node (lf 11611234467) (lf 855771894291857440) (lf 11611234467) (lf 11611234467)) (lf 132505178595533) (lf 3514795) (lf 9371927886321861476428))) (node (node (node (lf 1812045835) (lf 1022439172210409508) (lf 1812045835) (lf 1812045835)) (node (lf 105015642841239) (lf 990900782021263416) (lf 105015642841239) (lf 105015642841239)) (lf 7046996005) (lf 3473761)) (node (node (lf 7748434236364146507923) (lf 7231844329804901122060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259873) (lf 7584211023) (lf 113261777895476)) (node (node (lf 12013838499) (lf 140751985082388) (lf 12013838499) (lf 12013838499)) (lf 14698504387) (lf 16577781943) (lf 112162668904506)) (node (node (lf 97318390243469) (lf 8191291205416773091360) (lf 97318390243469) (lf 97318390243469)) (lf 14698569923) (lf 3211535) (lf 9372081028500401651824))) (node (node (node (lf 1207006484530069517) (lf 124809335144496) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 466997) (lf 140750239547452) (lf 466997) (lf 466997)) (lf 860233) (lf 3359091)) (node (node (lf 2214797335) (lf 1153043559793541132) (lf 2214797335) (lf 2214797335)) (lf 1613893) (lf 13577312604388730732592) (lf 131953878499386)) (node (node (lf 1324114368224616482) (lf 1153043560464629782) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 8707800064226900869260) (lf 208915598884972) (lf 139654889193596)) (node (node (lf 97318323159184) (lf 936838887815741476) (lf 97318323159184) (lf 97318323159184)) (lf 16577716423) (lf 3244315) (lf 1022424877082640398))) (node (node (node (lf 2214731791) (lf 15235481660) (lf 2214731791) (lf 2214731791)) (node (lf 105015911276699) (lf 8191246185913173721150) (lf 105015911276699) (lf 105015911276699)) (lf 13355992209000642461738) (lf 3441021)) (node (node (lf 1269787) (lf 972891878251429902) (lf 1269787) (lf 1269787)) (lf 1035941177416278210) (lf 9445818464106941382832) (lf 138553901154406)) (node (node (lf 7046832169) (lf 6789194540624220913696) (lf 7046832169) (lf 7046832169)) (lf 122609439695047) (lf 115457101795695841518534718) (lf 9371927873127721943092)) (node (node (lf 12550856883) (lf 936845484885508144) (lf 12550856883) (lf 12550856883)) (lf 122610379350227) (lf 3408183) (lf 1022424877619511318)))) (node (node (node (node (lf 598033) (lf 124809335013408) (lf 598033) (lf 598033)) (node (lf 1499191) (lf 855785088431390776) (lf 1499191) (lf 1499191)) (lf 14967070927) (lf 3391829)) (node (node (lf 1812111379) (lf 124809469689950) (lf 1812111379) (lf 1812111379)) (node (lf 8523341879) (lf 127558114541672) (lf 8523341879) (lf 8523341879)) (lf 8389501005) (lf 1490998)) (node (node (lf 990879889287708812) (lf 792714902304587796) (lf 990879889287708812) (lf 990879889287708812)) (lf 5302231115) (lf 16980549813) (lf 8043708252224643252268)) (node (node (lf 12550758539) (lf 999887084515196960) (lf 12550758539) (lf 12550758539)) (lf 132505178579089) (lf 3211529) (lf 9372081008709192351820))) (node (node (node (lf 11476770955) (lf 1022418281623388198) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 8191291218610912624696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 3424613)) (node (node (lf 12147925139) (lf 8560009903114404757516) (lf 12147925139) (lf 12147925139)) (lf 3825606689) (lf 16175194343) (lf 138550545711156)) (node (node (lf 10773132750418941878306) (lf 972865490508840982) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 44535388872717) (lf 206716105719864) (lf 113263388508236)) (node (node (lf 1062946280693907620) (lf 999917875270238240) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 22817570836) (lf 3178773) (lf 1022407284762116108))) (node (node (node (lf 13758505101) (lf 124806918275128) (lf 13758505101) (lf 13758505101)) (node (lf 101717107974297) (lf 118761215098940) (lf 101717107974297) (lf 101717107974297)) (lf 131957033582792) (lf 3375481)) (node (node (lf 3825475609) (lf 1153009475066789902) (lf 3825475609) (lf 3825475609)) (lf 112163609419970) (lf 132507191877809) (lf 119860458373196)) (node (node (lf 100066833784994) (lf 972881983451938842) (lf 100066833784994) (lf 100066833784994)) (lf 1695823) (lf 141304224719069) (lf 8855256909476329340980)) (node (node (lf 131953274978448) (lf 1153018272770555942) (lf 131953274978448) (lf 131953274978448)) (lf 999917878626533526) (lf 3227941) (lf 1022407285298987028))) (node (node (node (lf 5435957261) (lf 17181925436) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998013082) (lf 120960776126526) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1941675) (lf 3359103)) (node (node (lf 14698111123) (lf 140752253468686) (lf 14698111123) (lf 14698111123)) (lf 7047028807) (lf 679987) (lf 112161729380396)) (node (node (lf 12416524455) (lf 972874287273082912) (lf 12416524455) (lf 12416524455)) (lf 8781650092566125297806) (lf 140203773386943) (lf 9371873831031705026614)) (node (node (lf 12550824083) (lf 140749300006960) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3473723) (lf 1022405086678351898))))) (node (node (node (node (node (lf 286731) (lf 1044959918455324698) (lf 286731) (lf 286731)) (node (lf 33538661720085) (lf 1153030368069730352) (lf 33538661720085) (lf 33538661720085)) (lf 9224371956382669815962) (lf 3408193)) (node (node (lf 10805715087) (lf 124809066872900) (lf 10805715087) (lf 10805715087)) (node (lf 33539064504365) (lf 8560181070686570725444) (lf 33539064504365) (lf 33539064504365)) (lf 1859755) (lf 3506559)) (node (node (lf 981886983751221386) (lf 972859992816402452) (lf 981886983751221386) (lf 981886983751221386)) (lf 14027399367) (lf 2007251) (lf 7600869300864496861228)) (node (node (lf 12416589993) (lf 7010591498306157215776) (lf 12416589993) (lf 12416589993)) (lf 62127843434573) (lf 141304359002353) (lf 8855355991966666555450))) (node (node (node (lf 1646737) (lf 1022413883442593828) (lf 1646737) (lf 1646737)) (node (lf 105015777091763) (lf 999900278654730296) (lf 105015777091763) (lf 105015777091763)) (lf 6376005665) (lf 3440987)) (node (node (lf 12013707411) (lf 1044959923018727518) (lf 12013707411) (lf 12013707411)) (lf 17047216314) (lf 16175177901) (lf 1884262)) (node (node (lf 1318945) (lf 1153022669609173012) (lf 1318945) (lf 1318945)) (lf 13893214411) (lf 974903) (lf 8855419034664868462636)) (node (node (lf 33538124849165) (lf 990896382364074016) (lf 33538124849165) (lf 33538124849165)) (lf 1080978823225868432) (lf 3178765) (lf 9372081009808703979598))) (node (node (node (lf 11476885643) (lf 124809335062566) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 999920075904106552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870067985174806694) (lf 3457387)) (node (node (lf 152833727062034) (lf 140746884087820) (lf 152833727062034) (lf 152833727062034)) (lf 13356277955) (lf 17114718415) (lf 119858981978166)) (node (node (lf 810742502202319010) (lf 140747555176470) (lf 810742502202319010) (lf 810742502202319010)) (lf 121509793849541) (lf 1007707) (lf 126458467762266)) (node (node (lf 1450033) (lf 1153049058693939232) (lf 1450033) (lf 1450033)) (lf 16577716441) (lf 3162391) (lf 1022424876948422668))) (node (node (node (lf 148439304372239) (lf 124809335210040) (lf 148439304372239) (lf 148439304372239)) (node (lf 1531963) (lf 122060286967868) (lf 1531963) (lf 1531963)) (lf 131957033337000) (lf 3506553)) (node (node (lf 10805780629) (lf 990893082621181966) (lf 10805780629) (lf 10805780629)) (lf 1468229558448218178) (lf 141303419314353) (lf 131955220676686)) (node (node (lf 2751782949) (lf 7674584212968361459744) (lf 2751782949) (lf 2751782949)) (lf 114912858300615) (lf 1139548161054703836) (lf 8043699249423435006004)) (node (node (lf 3959873587) (lf 7010591507102250238000) (lf 3959873587) (lf 3959873587)) (lf 14564262040) (lf 3309863) (lf 1022424877485293588)))) (node (node (node (node (lf 1335435) (lf 1022418281220735008) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 120960776011824) (lf 134702591025301) (lf 134702591025301)) (lf 16980353229) (lf 3260743)) (node (node (lf 11879456909) (lf 140752723673156) (lf 11879456909) (lf 11879456909)) (node (lf 8389107765) (lf 140752253927494) (lf 8389107765) (lf 8389107765)) (lf 925805) (lf 112161729380396)) (node (node (lf 10403094669) (lf 7674566191972782178324) (lf 10403094669) (lf 10403094669)) (lf 14564270277) (lf 2023603) (lf 9297969755648862617644)) (node (node (lf 1400875) (lf 8191183119025716002848) (lf 1400875) (lf 1400875)) (lf 7583965201) (lf 17249042672) (lf 9371927876426256826426))) (node (node (node (lf 109962438312080) (lf 1022431475628900388) (lf 109962438312080) (lf 109962438312080)) (node (lf 135802505339063) (lf 972881985465204792) (lf 135802505339063) (lf 135802505339063)) (lf 1892579) (lf 3318163)) (node (node (lf 14161207443) (lf 7674485122781442850828) (lf 14161207443) (lf 14161207443)) (lf 4228358177) (lf 1957999) (lf 100067638165556)) (node (node (lf 2617548835) (lf 990906277163565076) (lf 2617548835) (lf 2617548835)) (lf 13893198019) (lf 2089207) (lf 113261777895476)) (node (node (lf 97318390292645) (lf 990899680899006496) (lf 97318390292645) (lf 97318390292645)) (lf 1794259) (lf 3293453) (lf 9372081016405773746266))) (node (node (node (lf 1206988890464952330) (lf 124806381404208) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 466999) (lf 936853181466918972) (lf 466999) (lf 466999)) (lf 7584161895) (lf 3457393)) (node (node (lf 100065759912082) (lf 999917873928060940) (lf 100065759912082) (lf 100065759912082)) (lf 14161600707) (lf 13577312605488510992432) (lf 139650191573046)) (node (node (lf 98967590600869) (lf 1153035863883120662) (lf 98967590600869) (lf 98967590600869)) (lf 121509793800333) (lf 2056411) (lf 138553901154406)) (node (node (lf 7583703057) (lf 7674674287159932289060) (lf 7583703057) (lf 7583703057)) (lf 14967005383) (lf 3326231) (lf 1044959917515800588))) (node (node (node (lf 13825605775) (lf 124807320944700) (lf 13825605775) (lf 13825605775)) (node (lf 94905178124558541550600218) (lf 17181671484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 909387) (lf 3375485)) (node (node (lf 14563942553) (lf 972881982646632462) (lf 14563942553) (lf 14563942553)) (lf 127007486173379) (lf 9445818464107210014896) (lf 138553095848026)) (node (node (lf 3288670245) (lf 7674593220167616217120) (lf 3288670245) (lf 3288670245)) (lf 114912858267791) (lf 14093884496544902529086) (lf 8855364995867386429492)) (node (node (lf 12550840499) (lf 8191183127821809025072) (lf 12550840499) (lf 12550840499)) (lf 12765696389844703002650) (lf 3375413) (lf 1044959918052671508)))) (node (node (node (node (lf 1597603) (lf 1022425977802244128) (lf 1597603) (lf 1597603)) (node (lf 9002839869819446395028) (lf 140752253747248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8523604059) (lf 3211601)) (node (node (lf 14027202705) (lf 124809335406672) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 140752254009424) (lf 1564735) (lf 1564735)) (lf 1024109) (lf 138550008840236)) (node (node (lf 14832377997) (lf 7674584206371291693076) (lf 14832377997) (lf 14832377997)) (lf 15638143177) (lf 1859763) (lf 8043699245025388494892)) (node (node (lf 12550774955) (lf 936836688792485920) (lf 12550774955) (lf 12550774955)) (lf 132505178595529) (lf 3547567) (lf 8855473095452583051340))) (node (node (node (lf 1812062219) (lf 1044959919126413348) (lf 1812062219) (lf 1812062219)) (node (lf 100617327796375) (lf 1153030368606601272) (lf 100617327796375) (lf 100617327796375)) (lf 195720318353476) (lf 3490145)) (node (node (lf 1220629) (lf 7305631306099873546252) (lf 1220629) (lf 1220629)) (lf 4094107697) (lf 8523735143) (lf 119858847760436)) (node (node (lf 8338730055520019054755) (lf 140752253517844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698504331) (lf 2023607) (lf 119859250413626)) (node (node (lf 130304007577741) (lf 8560226086891635212320) (lf 130304007577741) (lf 130304007577741)) (lf 14698569875) (lf 3244303) (lf 1022398488668962828))) (node (node (node (lf 11610988683) (lf 1044959919931719728) (lf 11610988683) (lf 11610988683)) (node (lf 466985) (lf 120959432949820) (lf 466985) (lf 466985)) (lf 860201) (lf 3391859)) (node (node (lf 3825410071) (lf 1153049057351761932) (lf 3825410071) (lf 3825410071)) (lf 5167980613) (lf 132507192074417) (lf 138550948364346)) (node (node (lf 127004935774371) (lf 7674566195271317061658) (lf 127004935774371) (lf 127004935774371)) (lf 8707854109071898132620) (lf 1711436586065690684) (lf 7600878312461798129716)) (node (node (lf 131953275011240) (lf 120957285400612) (lf 131953275011240) (lf 131953275011240)) (lf 14966907031) (lf 3277083) (lf 124809066430478))) (node (node (node (lf 5435957263) (lf 124809468690492) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 972891881472655422) (lf 105015911211163) (lf 105015911211163)) (lf 1958125) (lf 3473789)) (node (node (lf 1270046982567772170) (lf 1153035863346249742) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 1646665) (lf 9445818463007429755056) (lf 139653412798566)) (node (node (lf 7046897705) (lf 792721499374354464) (lf 7046897705) (lf 7046897705)) (lf 8781650092566125297862) (lf 141304358953183) (lf 8855473082258443518004)) (node (node (lf 12282388643) (lf 118759067451440) (lf 12282388643) (lf 12282388643)) (lf 122610379350219) (lf 3359035) (lf 124809334931478)))) (node (node (node (node (lf 598041) (lf 1022439171941974048) (lf 598041) (lf 598041)) (node (lf 31339772698647) (lf 882806686598266936) (lf 31339772698647) (lf 31339772698647)) (lf 17114587355) (lf 3424597)) (node (node (lf 3422724115) (lf 127558584303720) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705591) (lf 17181671640) (lf 69823216705591) (lf 69823216705591)) (lf 8389500973) (lf 1523770)) (node (node (lf 120957017735316) (lf 1153018271562596372) (lf 120957017735316) (lf 120957017735316)) (lf 6107537483) (lf 16913440948) (lf 8486430109994477797420)) (node (node (lf 1417261) (lf 1044923081459990560) (lf 1417261) (lf 1417261)) (lf 1080978823360118984) (lf 3227913) (lf 9298140911126400680014))) (node (node (node (lf 13624254603) (lf 124805710315558) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 1153035866164822072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731273252903) (lf 3457381)) (node (node (lf 12147957909) (lf 1153009474932572172) (lf 12147957909) (lf 12147957909)) (lf 1441185969646010416) (lf 17114734831) (lf 139650057355316)) (node (node (lf 95119098552483) (lf 1153018271696814102) (lf 95119098552483) (lf 95119098552483)) (lf 12249124497688531386436) (lf 25233899576) (lf 131955086458956)) (node (node (lf 8707655931444491223180) (lf 140751985180704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14967054547) (lf 3195157) (lf 1022408384273760268))) (node (node (node (lf 13758734477) (lf 1022421581366280248) (lf 13758734477) (lf 13758734477)) (node (lf 101717040857256) (lf 120960238354492) (lf 101717040857256) (lf 101717040857256)) (lf 131957033582760) (lf 3408249)) (node (node (lf 10268893333) (lf 1153012773601722382) (lf 10268893333) (lf 10268893333)) (lf 13423386818) (lf 132507057856721) (lf 131955086458956)) (node (node (lf 126455112851618) (lf 1153035864151556122) (lf 126455112851618) (lf 126455112851618)) (lf 52232238784583) (lf 141304224653533) (lf 9371765743541136310324)) (node (node (lf 1080961228892078224) (lf 8191183122324250886182) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1108007568621060246) (lf 3309861) (lf 1022408384810631188))) (node (node (node (lf 3288604689) (lf 1022424880303865918) (lf 3288604689) (lf 3288604689)) (node (lf 1126002723126591642) (lf 999917877283504190) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1958115) (lf 3383707)) (node (node (lf 12550627467) (lf 1153043559927758862) (lf 12550627467) (lf 12550627467)) (lf 5436416069) (lf 1666398940255895602) (lf 113261241024556)) (node (node (lf 15637749927) (lf 990888685782564896) (lf 15637749927) (lf 15637749927)) (lf 8781650092566125265038) (lf 9445881521099734106334) (lf 8855473083357955145782)) (node (node (lf 1482805) (lf 972881984928333872) (lf 1482805) (lf 1482805)) (lf 9224371956933029675210) (lf 3522875) (lf 1022418280818081818))))) (node (node (node (node (node (lf 548875) (lf 1022407286104293408) (lf 548875) (lf 548875)) (node (lf 11363464596172608782372) (lf 972891880533131312) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 139103053766861) (lf 3522881)) (node (node (lf 11879456911) (lf 124809335308356) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860085) (lf 140751985475652) (lf 68723570860085) (lf 68723570860085)) (lf 2056363) (lf 1409068)) (node (node (lf 10805797013) (lf 6051252713483388846100) (lf 10805797013) (lf 10805797013)) (lf 14564270279) (lf 2007219) (lf 8043591158634331406380)) (node (node (lf 15637815465) (lf 7674674284960909033504) (lf 15637815465) (lf 15637815465)) (lf 7583965263) (lf 141304291885296) (lf 9371864826031473524794))) (node (node (node (lf 1384601) (lf 1022418281489170468) (lf 1384601) (lf 1384601)) (node (lf 101717107957911) (lf 1044936275599523896) (lf 101717107957911) (lf 101717107957911)) (lf 23623090256) (lf 3473755)) (node (node (lf 14161191059) (lf 140752723886174) (lf 14161191059) (lf 14161191059)) (lf 17047216310) (lf 16980484301) (lf 1966192)) (node (node (lf 270361) (lf 936830091722719252) (lf 270361) (lf 270361)) (lf 13758980291) (lf 8523800679) (lf 9371927868729675431980)) (node (node (lf 90673421238059478307651620) (lf 8191210140623480274976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1728595) (lf 3195149) (lf 9371981937213971415130))) (node (node (node (lf 13624369291) (lf 1044959919260631078) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1044956072177893432) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 3285391)) (node (node (lf 100615582834835) (lf 1153029266142167052) (lf 100615582834835) (lf 100615582834835)) (lf 13624713411) (lf 1974385) (lf 126456051843126)) (node (node (lf 94569275629730) (lf 972881983183503382) (lf 94569275629730) (lf 94569275629730)) (lf 121510062301381) (lf 1007675) (lf 138553095848026)) (node (node (lf 3288702993) (lf 6789194542823244169252) (lf 3288702993) (lf 3288702993)) (lf 14967054487) (lf 3211543) (lf 1022431474018287628))) (node (node (node (lf 9664848010) (lf 1044959920468590648) (lf 9664848010) (lf 9664848010)) (node (lf 34638710399003) (lf 17181638716) (lf 34638710399003) (lf 34638710399003)) (lf 909421) (lf 3539321)) (node (node (lf 12416393365) (lf 1153022669206519822) (lf 12416393365) (lf 12416393365)) (lf 13893181639) (lf 132506789224625) (lf 138552290541646)) (node (node (lf 3288670247) (lf 972867690203217952) (lf 3288670247) (lf 3288670247)) (lf 122609573945547) (lf 2089087) (lf 9371864822732938641460)) (node (node (lf 3959840803) (lf 7674674293757002055728) (lf 3959840803) (lf 3959840803)) (lf 1794139) (lf 3391789) (lf 1022431474555158548)))) (node (node (node (node (lf 1597579) (lf 124805307662368) (lf 1597579) (lf 1597579)) (node (lf 828761849185206420) (lf 999917876343980080) (lf 828761849185206420) (lf 828761849185206420)) (lf 138553297944780) (lf 3342663)) (node (node (lf 14026940557) (lf 124809335324742) (lf 14026940557) (lf 14026940557)) (node (lf 8389107757) (lf 120960776274000) (lf 8389107757) (lf 8389107757)) (lf 8389533805) (lf 119858310889516)) (node (node (lf 14832328853) (lf 972865490374623252) (lf 14832328853) (lf 14832328853)) (lf 15638012101) (lf 2056419) (lf 9371756731943835041836)) (node (node (lf 3959791659) (lf 8560118000500578123808) (lf 3959791659) (lf 3959791659)) (lf 101553901283135817486237712) (lf 3162371) (lf 9372080998813587701818))) (node (node (node (lf 1138699) (lf 124809066610724) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 990896383974686776) (lf 101717107859607) (lf 101717107859607)) (lf 1859779) (lf 3375457)) (node (node (lf 12013756563) (lf 1152999579327774732) (lf 12013756563) (lf 12013756563)) (lf 4228325425) (lf 7584211047) (lf 102266661453876)) (node (node (lf 11208532131) (lf 1153035863748902932) (lf 11208532131) (lf 11208532131)) (lf 14698537163) (lf 17114783927) (lf 119858847760436)) (node (node (lf 97318390292621) (lf 8560172043696106668064) (lf 97318390292621) (lf 97318390292621)) (lf 1728707) (lf 3326221) (lf 9298240003512342544486))) (node (node (node (lf 1207006482650996746) (lf 1022421580829409328) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 3825639465) (lf 118760006991932) (lf 3825639465) (lf 3825639465)) (lf 62129454243881) (lf 3482023)) (node (node (lf 1253401) (lf 140751985016844) (lf 1253401) (lf 1253401)) (lf 14161633475) (lf 13577312605488510795824) (lf 112162668904506)) (node (node (lf 1368103) (lf 140751985098774) (lf 1368103) (lf 1368103)) (lf 8707854109071898132676) (lf 2056379) (lf 139653412798566)) (node (node (lf 132503030833321) (lf 990893084097576996) (lf 132503030833321) (lf 132503030833321)) (lf 14967005335) (lf 3162395) (lf 140752723214348))) (node (node (node (lf 1187857) (lf 124807723647036) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 140752387293244) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 909355) (lf 3391869)) (node (node (lf 14564139161) (lf 8191210130727875624974) (lf 14564139161) (lf 14564139161)) (lf 15503777987) (lf 8892402629997261095088) (lf 139652607492186)) (node (node (lf 3825541157) (lf 8560036935707285307424) (lf 3825541157) (lf 3825541157)) (lf 122609573945487) (lf 14093884496544902398014) (lf 9371873829932193398836)) (node (node (lf 12148170915) (lf 8560118009296671146032) (lf 12148170915) (lf 12148170915)) (lf 12765696389844702937114) (lf 3424565) (lf 140752723279892)))) (node (node (node (node (lf 106663500726410) (lf 1022431475360464928) (lf 106663500726410) (lf 106663500726410)) (node (lf 1098977826827436180) (lf 1153043562209460272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8523604047) (lf 3260753)) (node (node (lf 1204243) (lf 1044959922079203408) (lf 1204243) (lf 1204243)) (node (lf 4228341815) (lf 1153043564356943952) (lf 4228341815) (lf 4228341815)) (lf 893005) (lf 139649520484396)) (node (node (lf 14832279693) (lf 8191093040436098662420) (lf 14832279693) (lf 14832279693)) (lf 8560262142083443769540) (lf 1728691) (lf 8855355984270085161004)) (node (node (lf 11611234443) (lf 118757993709600) (lf 11611234443) (lf 11611234443)) (lf 132505178595473) (lf 3383707) (lf 9371981929517390020684))) (node (node (node (lf 9597722763) (lf 140752723410980) (lf 9597722763) (lf 9597722763)) (node (lf 105015642742935) (lf 972891881070002232) (lf 105015642742935) (lf 105015642742935)) (lf 195720318353444) (lf 3514795)) (node (node (lf 1243022086067363858) (lf 7674566187574735667212) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 4094107681) (lf 7449927759) (lf 126455917625396)) (node (node (lf 1351717) (lf 1153043560330412052) (lf 1351717) (lf 1351717)) (lf 8043708269824413548682) (lf 7986815033) (lf 126456320278586)) (node (node (lf 130303739076749) (lf 1153035864554209312) (lf 130303739076749) (lf 130303739076749)) (lf 22817685572) (lf 3260687) (lf 1022399588180606988))) (node (node (node (lf 13758472331) (lf 140752723509296) (lf 13758472331) (lf 13758472331)) (node (lf 466969) (lf 140750642249788) (lf 466969) (lf 466969)) (lf 132506789404873) (lf 3424627)) (node (node (lf 2214797333) (lf 7674566188674247294990) (lf 2214797333) (lf 2214797333)) (lf 598085) (lf 141303419363537) (lf 139650460008506)) (node (node (lf 127005875314855) (lf 1153018271965249562) (lf 127005875314855) (lf 127005875314855)) (lf 8707854107422429315212) (lf 208915598884924) (lf 8043600170231632674868)) (node (node (lf 1080961228892078224) (lf 999889283538452516) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16577519767) (lf 3178789) (lf 1022399588717477908))) (node (node (node (lf 2214731789) (lf 127558583386172) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998078634) (lf 990906279982137406) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1941731) (lf 3506557)) (node (node (lf 1270064574753816586) (lf 999917874062278670) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 4899528773) (lf 974931) (lf 139654083887216)) (node (node (lf 11342766245) (lf 7010555469509138186272) (lf 11342766245) (lf 11342766245)) (lf 8191291231262545068174) (lf 141304358756543) (lf 9372026952319524274228)) (node (node (lf 12282388627) (lf 999895880608219184) (lf 12282388627) (lf 12282388627)) (lf 122610379350171) (lf 3391803) (lf 1044959918186889238)))) (node (node (node (node (lf 1188989886728962064) (lf 1044959918857977888) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 65424633159703) (lf 936849882932019256) (lf 65424633159703) (lf 65424633159703)) (lf 140202699612367) (lf 3490133)) (node (node (lf 1812127763) (lf 17181728984) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866551) (lf 140752388292702) (lf 140200551866551) (lf 140200551866551)) (lf 7315497005) (lf 1671244)) (node (node (lf 120957017735308) (lf 7674674278363839266836) (lf 120957017735308) (lf 120957017735308)) (lf 5302214723) (lf 2023543) (lf 8855364991469339918380)) (node (node (lf 33538393350181) (lf 140748226265120) (lf 33538393350181) (lf 33538393350181)) (lf 941365585509941392) (lf 3260681) (lf 9298194954321929224270))) (node (node (node (lf 10403045515) (lf 1022424878693253158) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925142) (lf 120960776077368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108608413863) (lf 3506533)) (node (node (lf 98966248267922) (lf 1153012773467504652) (lf 98966248267922) (lf 98966248267922)) (lf 1441185969646010400) (lf 16175194319) (lf 102266795671606)) (node (node (lf 99517145063587) (lf 990893083158052886) (lf 99517145063587) (lf 99517145063587)) (lf 12249124497688531386380) (lf 25233784888) (lf 139651667968076)) (node (node (lf 1062946280693907596) (lf 1044956070567280672) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14564352199) (lf 3227925) (lf 1022418279878557708))) (node (node (node (lf 918828891648401546) (lf 1022424879901212728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717040857240) (lf 999913472794427452) (lf 101717040857240) (lf 101717040857240)) (lf 1080992019110232232) (lf 3424633)) (node (node (lf 10805780631) (lf 1153018271159943182) (lf 10805780631) (lf 10805780631)) (lf 13691822274) (lf 141303419347153) (lf 138552156323916)) (node (node (lf 1035927981128999074) (lf 140751985131546) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 44535523106831) (lf 1153060609606975724) (lf 9297996781644673400884)) (node (node (lf 1466419) (lf 1153029267886997542) (lf 1466419) (lf 1466419)) (lf 1108004269683425430) (lf 3162407) (lf 1022418280415428628))) (node (node (node (lf 5436088337) (lf 1044959920871243838) (lf 5436088337) (lf 5436088337)) (node (lf 4094124085) (lf 140751985426494) (lf 4094124085) (lf 4094124085)) (lf 1958091) (lf 3408255)) (node (node (lf 14698111115) (lf 1153049057485979662) (lf 14698111115) (lf 14698111115)) (lf 7047028805) (lf 2023669) (lf 139649520484396)) (node (node (lf 11879653541) (lf 8191147090228696973344) (lf 11879653541) (lf 11879653541)) (lf 8781650092016033906830) (lf 9445881521099734106302) (lf 9371981917422762115126)) (node (node (lf 33538930286629) (lf 990896383437815856) (lf 33538930286629) (lf 33538930286629)) (lf 9224371956933029675162) (lf 3244349) (lf 124804905009178))))) (node (node (node (node (node (lf 286739) (lf 1022408385615937568) (lf 286739) (lf 286739)) (node (lf 101716973740181) (lf 990906279042613296) (lf 101716973740181) (lf 101716973740181)) (lf 14832853197) (lf 3547567)) (node (node (lf 14026940559) (lf 1022439174357893188) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860077) (lf 140752253911108) (lf 68723570860077) (lf 68723570860077)) (lf 1663147) (lf 98967589650476)) (node (node (lf 10805797005) (lf 6789122476433113088020) (lf 10805797005) (lf 10805797005)) (lf 15638012103) (lf 2023651) (lf 8486313016404165951532)) (node (node (lf 15637881001) (lf 972878685319659552) (lf 15637881001) (lf 15637881001)) (lf 7583965261) (lf 17249059068) (lf 8043708259921224646714))) (node (node (node (lf 1646745) (lf 124805576097828) (lf 1646745) (lf 1646745)) (node (lf 105015777091751) (lf 140749836877880) (lf 105015777091751) (lf 105015777091751)) (lf 23623090208) (lf 3490139)) (node (node (lf 10403111059) (lf 140753059471464) (lf 10403111059) (lf 10403111059)) (lf 4228358201) (lf 16980484269) (lf 2064508)) (node (node (lf 270353) (lf 999880487445430292) (lf 270353) (lf 270353)) (lf 14698520779) (lf 8523800631) (lf 9372080991117006307372)) (node (node (lf 90673421238059478307651596) (lf 7674728328156437577760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 745555) (lf 3244301) (lf 9298239996915272777818))) (node (node (node (lf 7453250302387237781643) (lf 140752723427366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655861) (lf 140752253812792) (lf 3825655861) (lf 3825655861)) (lf 7584161895) (lf 3408241)) (node (node (lf 12282175639) (lf 972891878117212172) (lf 12282175639) (lf 12282175639)) (lf 14161584323) (lf 62129454063665) (lf 131953610063926)) (node (node (lf 98967322140834) (lf 1153029266813255702) (lf 98967322140834) (lf 98967322140834)) (lf 121510062301325) (lf 2072827) (lf 139652607492186)) (node (node (lf 7583703085) (lf 792723698397610020) (lf 7583703085) (lf 7583703085)) (lf 16577667271) (lf 3227927) (lf 124809066414092))) (node (node (node (lf 113259362508938) (lf 140752723574840) (lf 113259362508938) (lf 113259362508938)) (node (lf 94905178124558541550665770) (lf 122060555403324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 893003) (lf 3187075)) (node (node (lf 14563877013) (lf 936826793187835918) (lf 14563877013) (lf 14563877013)) (lf 15503794375) (lf 141303419117745) (lf 139651802185806)) (node (node (lf 3825541159) (lf 990882088712699936) (lf 3825541159) (lf 3825541159)) (lf 114912858300559) (lf 69826438225983) (lf 8043708256622689763380)) (node (node (lf 3959840787) (lf 972878686393401392) (lf 3959840787) (lf 3959840787)) (lf 52232909905947) (lf 3457325) (lf 124809066479636)))) (node (node (node (node (lf 1335443) (lf 1022421579755667488) (lf 1335443) (lf 1335443)) (node (lf 1098979476296319140) (lf 140751985311792) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826911) (lf 3457357)) (node (node (lf 11879587985) (lf 140752723689542) (lf 11879587985) (lf 11879587985)) (node (lf 68723570810925) (lf 140751985573968) (lf 68723570810925) (lf 68723570810925)) (lf 7584194637) (lf 126455380754476)) (node (node (lf 14832328845) (lf 1153009475469443092) (lf 14832328845) (lf 14832328845)) (lf 14564335817) (lf 2056403) (lf 9297996777246626889772)) (node (node (lf 3959775243) (lf 1153022670414479392) (lf 3959775243) (lf 3959775243)) (lf 114912858317001) (lf 3416479) (lf 8486430127586663841868))) (node (node (node (lf 1006739467) (lf 124809335046180) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 1153025970560024632) (lf 135802102669463) (lf 135802102669463)) (lf 1859747) (lf 3408225)) (node (node (lf 14161240211) (lf 6125039685380314759180) (lf 14161240211) (lf 14161240211)) (lf 4228325409) (lf 8523751535) (lf 112162266251316)) (node (node (lf 11476967587) (lf 999917874464931860) (lf 11476967587) (lf 11476967587)) (lf 13893197963) (lf 2023655) (lf 139650057355316)) (node (node (lf 95119232770189) (lf 1153029267484344352) (lf 95119232770189) (lf 95119232770189)) (lf 1728659) (lf 3162383) (lf 9372026979807314968678))) (node (node (node (lf 9887797121270329483274) (lf 1022424879364341808) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639449) (lf 999903577189630012) (lf 3825639449) (lf 3825639449)) (lf 925801) (lf 3539313)) (node (node (lf 1677910037) (lf 140752253452300) (lf 1677910037) (lf 1677910037)) (lf 8338874188302428700867) (lf 13577312605488242360368) (lf 119859250413626)) (node (node (lf 1324087979945549858) (lf 140752253534230) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 8117504253868195217548) (lf 2072701) (lf 139654083887216)) (node (node (lf 132503030833297) (lf 8191183121224739258404) (lf 132503030833297) (lf 132503030833297)) (lf 14161600663) (lf 3195163) (lf 1022405085873045518))) (node (node (node (lf 1140973581) (lf 124808529051708) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 140753058463804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 614443) (lf 3416479)) (node (node (lf 7969822190145161576596) (lf 1153029266276384782) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 15503843527) (lf 9445818464107209818288) (lf 131956831289446)) (node (node (lf 7046766629) (lf 1153012774809681952) (lf 7046766629) (lf 7046766629)) (lf 131405666967695) (lf 14093884496544365527102) (lf 8855419039062914973748)) (node (node (lf 12148170899) (lf 1153022671488221232) (lf 12148170899) (lf 12148170899)) (lf 12765696388194831515674) (lf 3359031) (lf 1022405086409916438)))) (node (node (node (node (lf 204817) (lf 124809066577952) (lf 204817) (lf 204817)) (node (lf 1098979476296204436) (lf 1153049059767681072) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 69825364451407) (lf 3375445)) (node (node (lf 1543675923) (lf 15235514584) (lf 1543675923) (lf 1543675923)) (node (lf 8523341883) (lf 122060556402782) (lf 8523341883) (lf 8523341883)) (lf 892973) (lf 1474612)) (node (node (lf 87971266199692) (lf 6789194534027151147028) (lf 87971266199692) (lf 87971266199692)) (lf 1663051) (lf 9224480056518695862450) (lf 9371864818334892130348)) (node (node (lf 12550758563) (lf 120957016965152) (lf 12550758563) (lf 12550758563)) (lf 132505178579145) (lf 3178761) (lf 9372026965513663807564))) (node (node (node (lf 10403029131) (lf 1022413883576811558) (lf 10403029131) (lf 10403029131)) (node (lf 135802505322647) (lf 990906279579484216) (lf 135802505322647) (lf 135802505322647)) (lf 195720318058532) (lf 3391845)) (node (node (lf 10268876947) (lf 972865489837752332) (lf 10268876947) (lf 10268876947)) (lf 4094042145) (lf 8523735119) (lf 131953475846196)) (node (node (lf 3557138469) (lf 6789122477532624715798) (lf 3557138469) (lf 3557138469)) (lf 1679437) (lf 25233899624) (lf 131953878499386)) (node (node (lf 792728653582860428) (lf 120960775880736) (lf 792728653582860428) (lf 792728653582860428)) (lf 22817685524) (lf 3326223) (lf 1022405085738827788))) (node (node (node (lf 11611021453) (lf 140754334122032) (lf 11611021453) (lf 11611021453)) (node (lf 101717107974313) (lf 140750776483900) (lf 101717107974313) (lf 101717107974313)) (lf 132506789404841) (lf 3252619)) (node (node (lf 3825410069) (lf 972865489971970062) (lf 3825410069) (lf 3825410069)) (lf 630853) (lf 141303419363505) (lf 113263388508236)) (node (node (lf 127005875298467) (lf 140747823611930) (lf 127005875298467) (lf 127005875298467)) (lf 8707854109071898083468) (lf 1711436586065690684) (lf 8486322028001467220020)) (node (node (lf 131953275011216) (lf 1044956070835716132) (lf 131953275011216) (lf 131953275011216)) (lf 1108007568621060294) (lf 3195173) (lf 1022405086275698708))) (node (node (node (lf 3288473613) (lf 17181728828) (lf 3288473613) (lf 3288473613)) (node (lf 1126004372998078618) (lf 8191291221909447508030) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1941707) (lf 3539325)) (node (node (lf 12550627475) (lf 140751985033230) (lf 12550627475) (lf 12550627475)) (lf 5436416071) (lf 974899) (lf 139654889193596)) (node (node (lf 11879653543) (lf 7674638256163890004000) (lf 11879653543) (lf 11879653543)) (lf 8781587041621250719886) (lf 140204310257855) (lf 9372080995515052818484)) (node (node (lf 12550824099) (lf 1044931877553012784) (lf 12550824099) (lf 12550824099)) (lf 121510733373595) (lf 3440955) (lf 140752723296278)))) (node (node (node (node (lf 1253521) (lf 140752723378208) (lf 1253521) (lf 1253521)) (node (lf 93696104730989123407855654) (lf 118759604322360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114587343) (lf 3359067)) (node (node (lf 10134659219) (lf 124809469722718) (lf 10134659219) (lf 10134659219)) (node (lf 12819316918) (lf 140752388325470) (lf 12819316918) (lf 12819316918)) (lf 16980517101) (lf 1687630)) (node (node (lf 120956615032972) (lf 972878684514353172) (lf 120956615032972) (lf 120956615032972)) (lf 6107553867) (lf 1040503) (lf 9298086849239174463532)) (node (node (lf 26941055082509) (lf 7674701306558673305632) (lf 26941055082509) (lf 26941055082509)) (lf 1080978823360118928) (lf 3293449) (lf 9298239990318203011150))) (node (node (node (lf 11476787339) (lf 1022431475763118118) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 999917876880851000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076870068535266394310) (lf 3359083)) (node (node (lf 1237015) (lf 1153018271025725452) (lf 1237015) (lf 1237015)) (lf 1441185969645944864) (lf 17114718439) (lf 112162400469046)) (node (node (lf 99517413499043) (lf 8191183113528157863958) (lf 99517413499043) (lf 99517413499043)) (lf 121510062301387) (lf 1024123) (lf 119860592590926)) (node (node (lf 1062944631225090188) (lf 140752253616160) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564352151) (lf 3277077) (lf 124803965485068))) (node (node (node (lf 148435143614474) (lf 1022425979412856888) (lf 148435143614474) (lf 148435143614474)) (node (lf 101717040758936) (lf 140751447654460) (lf 101717040758936) (lf 101717040758936)) (lf 128108541313192) (lf 3449251)) (node (node (lf 12416393367) (lf 828740400788733966) (lf 12416393367) (lf 12416393367)) (lf 13691846853) (lf 132507057660081) (lf 139651667968076)) (node (node (lf 126456052383911) (lf 6789140497428692369440) (lf 126456052383911) (lf 126456052383911)) (lf 52232238784527) (lf 1153060609606975708) (lf 9371783757939645825076)) (node (node (lf 3691421747) (lf 1153035864956862502) (lf 3691421747) (lf 3691421747)) (lf 1108007568620961942) (lf 3211559) (lf 124804502355988))) (node (node (node (lf 5436219409) (lf 1022425980218163268) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 999920076306759742) (lf 4094124077) (lf 4094124077)) (lf 1958059) (lf 3441023)) (node (node (lf 14698373275) (lf 5903633724897170210836) (lf 14698373275) (lf 14698373275)) (lf 7047094345) (lf 2056437) (lf 6862999537914772619308)) (node (node (lf 12416524453) (lf 1153018272367902752) (lf 12416524453) (lf 12416524453)) (lf 1712209) (lf 9445881521099733975230) (lf 7600977394952135344186)) (node (node (lf 33538930286613) (lf 1153025970023153712) (lf 33538930286613) (lf 33538930286613)) (lf 9224371956933029609626) (lf 3309885) (lf 1022424877887946778))))))
set_option maxRecDepth 524288 in
private def p18441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153455446398a922b3231bc4a915f518d62a48b1884d71514135456d8a8215b22f2c66f0bc9186633786188c2b19bc31b44fb8cf613ea2f7c67b0bdd16a632285a88b6b19142da460b8c8a1852303c6450c15178632b85e08b8f195c2e345bd8cae16f22f4c6070bd1187631a861c8c2318d430844718c9a11c2315c64d0c95186e32f865c8bdb197c2f6460d8cbe186a300c65f0c7117fe300860c8bc718ac2ff45dd8c56178a2edc62b0bb5173e33485ce8013199c00445a18cce177227dc65109f500762d0801c8b3f167c00e45998b3200722cbc59700392c8e2a08b2284cf1514133426f8a8a09ba134c54504d109b62a2826c955f14fc55745718a8215c21f6c54307d90fa62a183e887d7150c1f543ef8a860fba5b9c54916e52dc62158b7094e30e445384b3389422e02594c4a916512ace2a68ab2962315245994b0b8a922c42574c17502b12b860c98b0a957315345744aa382ea2b822bfc5490afd15f62a4857c8af715242bd45818a921602302c54915450ffe2a583fe87fb152c1fe44038a96100a1fdc54b07f510062a584008b1b1014302455f8a8e157a099c42f02650b3e21682ce888710ac22144418856110221fc42b087d09d62a6827484ef153413b42798a9a09e213dc54d04f5158e29f8ab88ac3151c2b1455d8a8e1582020c5470ab900262c68008807f019401f804109112e4600e80b50b7616625c7c5170162011a5c6c4830332065c28b8b8b875a0ebc00a4047890612040238b069713267451382b913f12e1e090811b006e01725c2c36305920bc24d5ca49057227024b3c9ab0862259a5c1c193020e06f2538c4bd06460de2476c8ed14ee0d745384b81897a0e4427745f38a7e17ca2abc4930a7e155a2a9c53f0aa5179e32685e696ff0c7c5564b7d832606fa2aac53f0aa92b3614e8b728be72b342f943bd877a145a5bdc1e104092de60c6827f15f12dde23f84ee96eb058c4224b69803a2da40284b73897615f25b8c4b90881187e30f867b0c5a109231dc64d0c75166e32b859b00392d7e00e8b5f02712dbe31c865f0ce12db606f802a8b87199c2e146538cde194c27d45bb8cd216ea5b5c01d00962da62d2859896cf025c0614b6581c2032a32ac65f0caa13ea2d7c6670b5d184e30985a58cd216925b1c09100552d8602b81bc96bf175c2cc4b5d839e00aa5adc18303a1176632b85d896b315242a682a296af021c015455181da00aa233caad08ce154259fcb3f080212241d983b116ab06540c8801496a70244094802707412d460fc81f7161d2d3e2a48529097e15f22c8c545053616425a6c08f02512d2e049802a8bf7181c2fd456b8a8215ac27b8266969318bc2134b47959219aa57cc545052a2be25a2c09307462d0e01481da968315342ae850504e92cfe240851108012cf622d8b3b8306098259cc32306992c4e2a68aa704f62aa40fb81f916252cde24f85888b9b199c2e6459d8b3a0072553c54d090e065c0cc8aa6887b10f422f4b35894213a2321c4af0ad111c63218470966712ec2bd4b2189460cb45904b118a5615ea336c54d0a2a07dc0fc8b110805163e2c7866c96630e0c26645958a8612642ca4b2f94ce2cb615a8a42965712a45934b2983262c9e02d81bc964b19ec30f456f8a8215ba080c54d0332040413d4b23896e15ba319c66d0cde180a2c8c5270ad914262c8863283af0ad44e041d383ae00840e943df8a66090a1ecc3df0a120f62590c4bd09112c7e197832b00292c762a0855115da14962a08525096615aa58dc42b09820bbc29784428cf30c8c33c4b198b0615f231fc4710cd619ec31f4b17935a056a58ac42b085e056a313c5910c4d1886337862096270ccc588c33100292c3e194832500290e7e1cf8620961b011416680af00292c2e25381b89613071c2654b07885a10bc00a4b058ce6183e326860e9607132c336866f0c8d19e62548ada8b2b19e42ca866b0aa12c062a0856a95ff071c2664afd80b606ea576caed0cf1097612e847095f7016c0df4af983c6099a57bc53f0aa12bd618583e28ad315042b44af381da0982578c38509992bbe30f8aed8cf619aa575c09f01791676322859c842f07d428b80ab047908360ba812d028d02961068505042d028e05280a30a2d2ba60f5827495cf14cc0654ae583d208f21e1c3bb0786145a571c0e500552b86096814495bf060422f4add8322056a4d9cadb0912152c08149ad82ee05d40dc49a7934e26b417d89b2934f0bfc17e89a695b715340c9848895b3089c14f4ad782f200aa1fcc3f909110f46193848887970f441e5851695ab270c26389b495a710ac2a485290a2d2b4608282148baf19a42eb4acf81d204a2304c6670c112b362ca85578cd6155a565c193037e043c13d4ac98cf617ca1cfc58f0cf90e6e1cd8023073d2b1e1c0831906792a965528402958b07ac10a4ac38c3e0e9c16b85950c2e0ed2560c5330a2d18162a384a5064e158c28184008b27164c3024abf955618b255ec54b0756106419683fa9577152c1d58419065a100a55cc49b051e154a55bc67d0beb19bc2fa4ab587021092559c19304f12ac622285388c8307c4152425d8cde190212dc25d004a096a557c4990aa52ab62a183a707d12aae33d86789553100428a827a954f1004552c3b107660052551c52d0b01116e00f802503b5116622c802908b5) (ReplayFast.packedGroup 6 0x4e22dbc5ff0b6d0d5e239847d06a10d3e1ab8477069d22b60fb819704f51e3e2e180c08e3f11e424383528df7082405e45cb8626117a1bdc5ff0b950dd61ba837a8bb700a462145b181260e8a230c0251851001e0608007029d0e2e04981d8871305a45b440a9880e2f8a027c4c5167e013c5a9804f0152071c0e18b0b08fe11cc1c486850bb606f21c4c0a9038e070c585847f08e62cfc1c283870df62c9c39c404f81522c2c23f8473167e013c23085b1056e0e240c3838b152a131c55045b1838e070c4da8ad5070a0e1c0c086fb15fa1ce2230c04f01522f1426285b115aa26ec18984608b63013c05482b714da0e2e2118a5e87130ae451d84231355013e05481c703962cfc262839b066e11341c585b10742021c04688d9117600bc1c4804e8b630c3c4dd444d805200841d0438b81520ae415b8125167e13141cd81c703960724295857f07160e84181830f07b23124520438b978a1314046844d071600bc461444d811a021c0118337098a22b447c834511de118447e82fd16d10e2e0468023066e017c2d985b10b4a01444678345118a166c17e846111a502a659f84c501520e6c6368337141e0c3c1d0806d010e023446e88bf005e01341c4c5a30b5e017a054c4c5119202a41c4806d0716076422689b48bb7044c5494389919202a438f84c507120e1c2ed471f898a0e142edc9b5011e0764226c02502510e2626280a903a62f1459f88c9161611f423f847307122f0c59f8738871313140e98389011e044c0ec817d037d0e2626281d3033626d41c4844d03b205840c1818502fa263c4e185db01ae243c38dc115037d176e0cd8b691176016c223878e889b022c04288bb0bb62362054cbc5167e232458584ab08fe11cc295857f141225fc1c2838b070e0e245078a13022622fc5098111021206f448d844d019e035c49d89ef04520a7c5b280a904f51136509844d022204244fc891b12aa0a2404c8031185602d2226c71b0e222da4205844d0e3e123458148c99192234650a8423141123260938125098a074c0cd88c903b2060c468842314760ad452f48d194920ad453648c9811602144648a9511a223ec1c283870bb700bc2ed80609193108c46488f315262a3c017804b0b4e168c2e385af00c210441b08a890792252c5b380f5125a04344ad4c6d81260e84635c02903b131a6246828b0aa5142e23b848703710d2625383418a321582120c3410692122211cc2410a1608e2633c097018131560408c54815b02b428b4c658262051a631c0b50002012a630c22f044a145a119c2330a2d176e62f804e8b83176c2e04c5f8b4a16c2615cc2b009930c600f839c8ba302d461880c281eb027407a80c30b8e1742033c0350102019a2fcc5130a0e08fa2b5c54508e217e4340856a956f2c0455b826698bb05f40a34b0396062bda617cb1f185d316e0bf814498b3023c567475d81a2313404e85b30b8e030a385c75d04fe1c2a62bc28904fa1c3a62ac03500b9298e1da86190cb529665318a5908462652629c4651601314627d8658989f08ac1138b70989b00cc0304c4b84b6097c072821496b302145ac803e989308a406f825e988f2e2c1ed4c4585860b6a621c02704bd310630d867e987f04ac09c4c3d8362051261dc08503a11bfe146828105161bfa0afc22702bd30e60c98c35183d30de2a681f1158130d6282827a986713040ab8442986316ec2e24c2f89821222616c495181930ae2d485be84d3078413e82689853007c0ec4c278a3e15b2309c613009d309627a846b07d1308e34186750ade119457b4c218a5a0a742be4c1f894e010260ec1f10a2d306e260852f05de10fa60cc31308c5305e09b8434982b14640204c138a421952608c1f302b5303e1d383ea981b0b5c21b4c0b854a2fea604c1eb171a2ae2603c24b0a75301658f848898072e3413d4bc989822f22600c52f08852ffe06d80ca97fb043413d4bfb83d609da5fcc61b0a752fde014802507c52fd624381bc97e7078c134415f82f2057a5f8c0eb07c6008c0944bef81d2097a5f6c01f07452fae0f5821097d316ec2cc4be7803e0f8a5f2c0ff16252f8e1938bc297c303fc5eb4bdf894e15825eec27f031a09aa5edc61b0bed2f660c9827497af0c9c203840097ab07ac28b4bd38952016c1ab4bd189262bda5e7c40b0ac12f360c98ab8979704fc0dc4bc985de0dca5dfcbbf084d2f1e16382d8978b14a425f857a978712a402d83529783126c1468552977f18bc316858f15562bdc2328568977b2aac1f4846b0ad12eee31383ea97732bb42a94b19963219d25dbc553176b2d1c1344bb382f605625d8c03f06ed2b2e16b8aca975f00f40324bad8b1e196a5d5c0ed07c52ea62248538974f064c13d4b4988ce2d225d2c61b0c451776233865b0a75167e2cf85dd029d2e8e2248669892a19a2565cacb0cad2e865778552973f126c2a94b9d85ae2a1a5cdc4070699119e310858f08cd2e6606085c30b2d2e5e01e8066972b10cc30ec3b50c3a18f25c9c49915ed2e065778554967f130c5854b1d881612942ae4b198a12109257dc31b07d12b3618f83e895970ed4554c60d0c452a9605380ca8cf70c6c1f6466f89322c72334c2d70865199e0c284608cbf130c2bd437588fa0dd232ec4490a6d195e18d8aac8ca3152c59f464d8a9a2b2a233c53f08cd192e2a58aa48c8b)) (q (ReplayFast.packedGroup 6 0x324014830f04be057440a83730422201c1ad843b0ed10e2e0bf8c4886c3129c28085610906144c0898111037e06f4660808f159e0842024c07b094e14042b0840b09060104215819b0b4e168c2de85af009216ac0df81bd02ca33041b0810907150d860fd85ab085a0b74289850110221edc3fc881d021a0bf43eb82110f7a00f43e7806f06c220ec40b833901da0f8c187881486c3033c3f78817196e0f14409806306c2206a3dec7bb016a033c65787ee8f77025458345ab821e044c3fc40498b4e16f403d84a70a0215842a780490226014c08a880d0fae02642d5880b0bc707fc06b80b48b5703c424185ab19362dd40dc45ab8fae026440685ab0bc6169c2de85130a02066c0fd821502820a4405a8265019e203c62487ee80930124078807b094e120c0de87b7071731641c5404981e2129c2418049037e06f4660838b0412316408b47b5819e319a1c5c4a7090606f40df8cc10a0201040be8513174e01ec2b0821111de0444405880d054e203c023808503b2057e2c182a280f7129c2808561081610b416e8483008210ac0cd807b02ca26b40df817d1982057c0868209071621d43fe886d0f7e216417e8075198a03640b9859b0b4d0e2e2538483135a06fc03d8cc10a0201042b0840b02fa057c104842d05ba0e2c15a885c8717066c03d842b094e14040208165090626b40df817d19821584205815f021a08241c587b287130e242d347b3856a21921c5c42b085e0bf415a87bd0ff601d4018815b009620e42d38169071304942cd415f83f610ac0b2842d05ba144c280819b04220e243da838b0f761f0c17e82ab0f82057c3d9806d03b11eee21682dd0f761f8c3e282ab0fc11f1617e8075085631240af87d50fb603440b48b6906721f942d8830f0fcd1eee21682dd01aa1eec2d385bd016a025c1558c9f10f631243f847bb80ea10b416e804b005e327c65d87d087171f2c44487eb00ea1eec0288339071622523ddc0d50f751ed62158165085e066c2738b5f02b61ed43e588890fd6225403a833901aa01443ddc5a70b7a02d404b82ab0fea312443e47b58f8a01f43d987b5107a32fc3f147b580fa1ecc19c8cd28f671ecc3dd80d50f69334e03e8cd30f661f6c0b4812516d1334e06a883b0f761ed60b4859d0b7e02d415580970f8231243da483b88a62da21c4c42b02ca10b416e842f033621d43ef886d0f7e0bf406a807519a6139c437815b06720e2441d4cd3885a0b7464f886c99a303b4666c30f07c5327e215844f08920b5c3c949ad8856129c280804100f605942b0840b085a0b74289810f00a604540d8821516ea327c15a89ac993f327c4324b758a22144c0c1826101be333a5afcb5f11120bec44a482190422dd44194cc9840630fa4d6c875104e10c4436416589c6116203dc4a70a021584205842d05ba120c21581bd0372043c0298115135a3324653818103f6117c1798313160e02546658ccd10961f7c41d807b02ca2e42665c0d50fcd33266648ccb199a00a4012817f07c62182666c5110a2610bc280814704223334667c0b1160d333615b82ab189221324d6c4830a22144c215842f0a0226b40ae820d160e084411680b0999721d442588590ffa1f7c436817100f6326c06a809905fa07ec5c84cc98a2610bc28082450422051c014802507c60ad44384cc7806a0192662c075198700c40254cc1885e317265ec0e707c51f6665e87df03fa1f6265ec1ff0402209a410c16f02d220825afc2ff05fa220241fc12b16bd1f163f288810f8a20fc06a82fd00ea32f265fc0d5197b05a42cd85990b4e318e2dd8c6286970d2c16e4cbb810a076265cc209193520de41b885302ca211241bc17102d220da44cc8171122108c44c4cb781da0c141f14cb58b92030a659c021003e0982658c02700520982657c0a7160d32b6215818708be009c1304c9b885e326a2f5cac90bd532ae06880c2995315d42c44ca7885e32960c08146972b125416b8b94994710b416d4ca1868a0c2416c4c9f904a10c442e4c9d811a0e7264dc17f028d32662188204992f05dc0ad4b118b062c4264ac093074103f607e80f900292bae257851f160110f6183817b08790f5625e81d8879f0f3c1ea851684eb05e40ae423395ce08cc06540db81b62baa0fbc1f7032e09d25d9c443176610fa649c387070a1ce2648c4a9037d323e045809306a12c4e07f84071625137e26f84d9091119b628a866c991b121c0cb81990c95322e5fc867e99130a743024c87830e03a41304c8586460e445e44c83864e0fea640c58315f931fe007814698fb127c60a4c7b8cb214ea279c2af0a7513c6279847309e131e657783ee98ef2bdc5778acc98eb187c5664bad975a14da639c41b0b0131c632484c898df19cc31584c88cdb100c199866c98870bbc29783d69857113c29b4c1d8a9a3072614c67f0c3614da604c58300812f8e0be81d097432c0423682668c93186c3244b7b84a22dea593c1f104e92c262488b0896070cec1bf84e895fb12ec585463d8c761892308c6110c792b5618682de9543077c27d4a9597422b32544c5490a5a26ae0f4851692b70634133494b825a056230ac6150c8d24b621a88fd0a7110ce227843291fb185432d48fb81d623e6048812891df07bc05c821091a707040de813f032a0052467c2850aa523261d58bd6918b153460441398402) (ReplayFast.packedGroup 6 0x2a626b4c19319f134be51e8a45135a0c4c6974aa18cb2148c5504d639ac61a72628c54503c6148c6288c069acf07a405d82590421359625f843e9ac710cc3524d6186160b7a6afc1e30a46301c324865a9ab318ac3184435895a112c2908434886710cc2278d590c7613d433085369abb0e04208861f8c3e195a6adc123022d356616b861d08652f9e3fa830f17cd355e2088b7e9aab111460d4c078a46301a565c3a71595354e6588baa896b0b5c1da4471896a0c7c2384d5181920ebc0584d4f854a2ae26a6c5331719037e06f8b3a9a97120428b40098012168a4f4c9fd13d135260f5827a9a8f0a945e64d39854608f25e0cb47178127f669c89fc9a8b04b411f4d43825a056a6a0c29d17b134fe15682b9134534f604c80b487070e0c66d4d1b891e346c3344d3b81660eda69cc2af12f52fce14a8bf29a6f0eac28b4b0983ea005221ac435161110ce16b843296f709f45bd4d3585b60d3a699c4a519c9266e15982b9133534c60138d2f804a118a682c37f06991856258844f09160b5c1c184330c2a132202cc1ed00b10b6625f85290881019618582d880b30644682405580b201540324d2d86460d4a695c44f161134a62fa8bdc9a4f004408140ad815a040a1e8c4a107a1201e06f88069a4b14bc5b84d23804a007c0e84d218116017268fc0a7195d2cc62588b309a3b008400f825e991b3234336827a93c711243d6443785ae10dc1f7c3a706360fba4c1ca1913c60adc4c14d1b8c2a132a21bc63d086d0b1616282dc9a33060c12f4cd599aa09ea686cd0d0df9345e15589889a2b039c05e4d1385da005265dc289197534460bc815a976311fc24184871761343e0c281da9a1b071c3a74d0b9a160ab415789789a17279c158898697970944125875a8ca712440d346498a860e9c32944358c9214da1ffc4a309dd0ece0c88bca8667124c21a4331866203f41fe83ff07660ccc00a43b182ae04ca198c3b106620fea684c32700b60d5625483548a73148c29c4d079896083a5d9c01305962eca682c13f0265340e0f58ba69a03128c67fc193037133f624f863509fa0102648c18708c517ae13e813712b617ac5bd4bb9984211fc67c45278502154c3358ac9052e149c57c846d17712c9e0c98b2698bb12a46488c5d03792d062538193168117a62f4867697732ee4580495b83c20a0c4ad4c2f885630ba601c54d180500ee072803a952b104454a4b8d8a9a2e32477c09d11dd33de0c385ca976712fc5d94cc9893e33da3edc0d70fb500ce0398032988b058c66447cf81ca1f3a3e5c2450f9504e60b68138975314845d44c3f82c630fa219c48b086501ee23a807a8df7039437d4c338a6230ca61ec17d18792d9e0678b668c6b12ec31a46398a5a18e2180c301188933ee1858ca2970b0c0c5c24ae9825a2ba25d9c529176533e614e8b2699d707bc6754b51961e2d4407b827a8a73092c29c4cf78b06157255bc46508d22ada67ac531088515460c18550828705f40a145f1862213940c28462843f194c2f8821e99e700a401181b1187a002c02e4cf18052008c1ea4b97810e0db45cb4baf810a2eba677c47308fe06e2676c08700d1010e0228043091133ae0f6801483ab024c0ea4ce9810e0e72673c4bd064612842444b6381ba2d8a5b9c52b16e52f562a68bd499cb102c1a04ce3974e2b6c670c0fb01ee2c1a66fc4a114e23376042803e99b70c6419d45af8a7613d41da40018b5e170c0308001018133665ec84a70a0a158266bcab90a32335623c856099a70eac20d83fa997f12e421f4cbb826e271a657c0df0452032a63ac025004204a2056c0af0159319e017806f0099318e01483e296eb06bc2444b6585f616723fcc305005500ce01987f891df01f406888ef0b2d1e3e18582da8b7302d43c785b8967f136c23141c181d60f8a0dbc1b708f207024d6c31307c523be2e180c286f70dec17142c385860c0416c487d80f20ce4026485b80620132424c52b083e1fba41dc2f705c120960c3802a903703ac0418128902700bc0378060846f03b412f4231846208dc28b422b85820b82111c22b0446145a403c18704c11ff62d28c628ff7007c105c02307c5081e0c3845e807702f4103820b0a2d00e601c803b09111fe61ae80608c270bec0398339005e184c1c6436786ce0dbc24447f5861e0e8a3f7c4c30b011f9620f8b3e8fc30b1c16e47db8132080405a47d98026003c16d802701791f5e011802105b6004c0a347d5814e2d923e7c20b04c11f2e3de82af10d51f1615882ab10951f063e0884b057221623e0c2b5056e21223dec2b50556216a3dbc03d160d1d76038875c80f7120c03d4769874e31d22d5c5ab0daa0a5436545ab852e0a6435e43618fb2209442c82030fb901ee0df8cc1037901262538501008215842838511090610b40cd840b05ba01ec0248361102216ac08681150ff206f43db80310ed2012c40a806f09ce16c41cd87cf061e0c0c1b683d68b5701ec1b0880d0092129c2808561081601043eb87bd0b5607ec10181ff100a326c40547bd885a0b7440884830856066c08781bd0f6e059440e8769102a139c64f4769867201e402845ab80f60d8425385010082120c21585ab103a05940dc818108be0c4c40b45ab86c2045c029807b0a22144c40b8ccf08f61204289842b085e140407083c9078a2c1c1f188131036))) (q (q (ReplayFast.packedGroup 6 0x78c2918c070cb60fec3c2828f0c921e421fdcc070cc6142432d81df0496078c2918219081612942b08505147a288414486490e4a16341fd8327157a103c1e08da5084a28c42c888e28e4b1e2c3a187248e8b078c3af8765051e129458e840b0ee216241d38c0714c6196c16886211aae1db4202c32307220d32147c40508122a9a102c563051e04dc10286708e870a945ec4741872212f459a472786662dbc5e846318c621092384cbc116f11c0e603865b0bea163c57c84690aa50f462a583d08cff12846b143b183e60ec2322c58319f9101620480ff04f6141420286448ccb125c2248c1711fa2ea230ac30f073917be253855c8ba314a46b2459186ba1b9a214c42917a1157e28c84091af9105e16b84168a7319cc3078416889711245d188fd0a6d10a62248bac882f0e0466d440588ee1582110c4ad0896088214dc4b1070a1322110cc710a6d087e067833083c7087c110821903c612ec6398263053d078e0f182811abe1d140f18221043e160c24f827d008213f428c8b111abe106c359421f843e078c140829b0ded0cc604b85d085370a6c110849f03c609f410f840906821aea14dcd5f043e1d1a110c21905360884198858b180e357c0f186630a1210141318c0c880b0a042c5879b0f4e0e14027840f08490cc6110829b043e101460381e30cc2198c140827f0c5614243d887a30e4e0e14212840f0662101c2148799056e123c598433184fa1ddc1988191027e18dc30a8798880b088410f8d5f03c60a043d542218536087c6af8c0703c6198c13e827f0a12088454c8417080a10242ae855f094e146438187090c2a1c0220bc417009e103c21283850ece36fc38c4417882e1c8a110c58904421024581855d094e1464386429b8536162c3f281e305020a6c10f875087fb0a045da85548537092c10f8219180e196c2fa8b791abe078c13e829b153210243f282218e4a36fc3b841e39abe078c29182950496301c32c85ef0442196c2fa866517b6099c068818f01e90a6e54c8abd0aba157c253851904b6289c13e8ce4843f087c33f8591081e0a6c291852503c62c8c1fe824b180e314432c83a50bde088405f8743095714bc6dc44179b7e1dba1fec67f1646087c14d85231b81087e10f867f0b22103c14d8523160211b40f18c070cb631442fa83a504de03c420483fc843f149c3a0829b0a4619fc58084b70956149457581e304961e7429c829b03c615143d387ad074e105c10f453983c60a6c33f85250e821d2c29c87448f3b1e6c3ce879f0a7314bc29c47418a4e19fc2c8840f0536148c580846d03c6301c32d8c510bea0e9413780f108060cb43a0467f8cfe372630d8c068a4f0a042934dc7882a1b926e2cd1d159d2ac65588c1a899b0e1c24784cc98a7196c32c858f1556314a6e1c4bd1809370658084b70e7d2c8e2918b229b1b14642af4c0184060ee2591c1e30a8a104c1d38d8c8ae310545914417829a30021cfc571082e0e7a6dfc4a71829149e29185269b7b104c57d4dbb882a2ad26dcc2ef07c130061778c008ae312dc20b85708a4f078c14d85268e8312dc3a04db781423452173c4550a5e12e4173843e9b6b1a7c60d86a2880b1294202855c9b67064c0e840a5816602926d8caed17a136be25184ea9b5b064465242058bda08126d5cd1308852f3e2528bce9b530ba4167454187c60f721fdc327080a150428183fa9b4f03844d64da580ce2e5c1a94d9d86220e726c6cd9d0b212d1e0c682871b1a2d1c1334da3957211e460a4da18a5e0bbc62187d507c1190e28f86429b3f150c2b48d9d8caa19fa2a0c4a50a81366e60d815a9b33160c31c4d97875630da6cac6550c460fa2554c3b715520fa2669cc7308fa334a6c9c47f0379320e2038c8298a7314c57b4d91894606f26c7c3db196e0f82684c4071a1136361438b9e9b172bbc6074d898236048401b81029b0f03fc5d34b0983e62c2256acad505be0c242764601892a18026c2c4090691360e295841b162135ce2958516981b0a7c6b9456b893a15aa515cd0b145515fe2bf8c0d0b0136061d5841b0805302e07f8c0a9aff102455e456b896e0c642b54d7d8ac211dc6694d7b8a3210245814d79883a1fba639c52b18e5303625d858a8c03091416b86010c1a303409a80a501660ee26b7cd53144d2cde2978c029607157c59b85608c4b125416b831b0976127c588840f0cae189431d860f160619a25fccad505be0c242744b03888a2c0a5d0c6270cad2ade20b8b7e8a8310142b04539874e092c28f85410c92087c32d814d1ade14e2293cab70a4d2bfe2488afe96e314c45b84acd82ea056a1cfc39f159917de14b851f04a2078413e8bf90bee19fc5d041d783ae29b2186c30d1945075e0eb8a489aef0f6c1ec83ad05e12c5e0df812d162d337e66f8b329aeb0c9c2038cd29ae714ac20d857e98d7008c6354d7197f219c26b7c44516e12a9e07f8aa694c7298c6034d6387220c8c1a84ce387220c8c5e14b5183d6064c6718637027e2d425f9c30905bd19961258295180e19942c982bc8b73025c06785b897b72fcc5ed8c069533358c54c86a49adb29846a98a2095432a846034d6b935a306a697c3850ed310443b44ce584fe1c1254cc44f0b161294672840b1a5e2a62682c3171a092e965d28d569a5f09442528ce50d2d32460758128953334bc6588d531922) (ReplayFast.packedGroup 6 0x213c57c88111602220403c87c3107e01cc3e8483f890211d441f8c54960310ac2f888890892113c44584e70ef52be615a886c88bb0614271845c95df035405a417784ea05dc42e82b9109d1f2e0b3821b029d1ef63de87cb10b11ede27187b682ef10ac217817702b91ede3db8d0e95d7226c17f8890958310b4650488f911e229a55ac2fd110509d6215842f04e9223e423843b111d2a9e0768c6304bd20d6453888b086220d242ac4830a262152550c313135a009428c4a9f86262a4a3cac1870f292a4e0c28518950b10bc3d44a73909e28c640882b710d9287e0b2889c928f1efc436833910dd23f62418475037d2316189851890d30374094485f907210ec42f4867885610bc64b485599c209ea3a6c42b085e325c2fc44ad895a1d3241fc1130699209641a8855033e1f323e0c83510ce08043f647b78856008c010845c8f5f1f04406880b056620223d4c17d02891e9e43b8867056a207a3d0c82f086222123cfc0a70f6d1e6e26082ef19e91e663fd830f07411e5618885188eeb0154462474f811e2d6a3a2c30f16ad1cbe4df8a9308462a7a381c01302ae0bc2378c51f08261eb463d46dd96122b0232ec5210cb919a625b87448897148422546558a6607cc28b463f856e0ac4528463b813e2ffa2a0c0cb0a8118be07f8ab28c23360423e8c728c170eac6d046018b1217ba2f9c4a7032630d42b044038a96352c20145af874e195229ec4930c7e1552136c5f304d91466215845e89e706040a24467841e118e0bc8c4a88a7015410a821102fe2fba220c54b1a6d105e262858887a3118c22143a99546110c2318440871b108c539426b974a301a02ac7a700aa09aa16ac6cf03c61b0a135cbd10ce2186c6038698814b13dc29b405580aa09ac27e8519014a106c2bf426b85aa1a8202ac2d5014a1464149829d0d4e029428c850109262f4419986730cd6183c5648055082e1a741c686a30d420a0420d84bf0e5e2f14078858b04d6062c1e8438d89262f44339860f082e1a7405285030f321b3a02ac333014a146427e80550d3a287c1d440558d3e107c02a42d5814a0b542078411074e146427e838d0dca015436e8b9510d21124378438d814a146427e84b50d3a1a7c02ac0550cbd0b5628c81fb0d4e124c5e8879b05aa19c202ac0550b150b561d3860d076a0b541db861b1596124c5e88b4908ce19ac06a862f0c8e2c942128c0f07d201f404c846b016a16fc305838d089e132c15c853c887f0a043814429892a184433443338a4210a2198c6690c76198429b84f5172902964a3833109262bdc338861b0a6e19cc31d8333026a14f4122860d09ea02941db43a9907e19a2198c44f09e60cc44a383a90f2e11243d78445183623f43d043318752251c249844909e60cc43ca82d715ee19c4306861b0c0216ba198c4fd0972111421f830107521a744a3849303f60b5c57b86710c1a186c2d783310a32161a1d4c3a9128e1124227844509e6114c3a487a917a219ac5928d571509114e22283a9128e13cc28c85870e8220943a343b982ee07621d4c5031906251c249844909e61d3c57b86750a1219c430d860d0eea113c3d784a1064e114c22881fb081e10941bf807d0f3e0fd41a682d10b5e0ed41dc80d907522e423bac9470926140c57b86750a121dd4213474f89e6113c27e8445146210fc25c874e9463113c2798a310de92a1660d87a094630c0419384a11736251c1bf84930a062bdc33a85090eea10924a3c4f30a321bda47ec49317a219cc3078416904b13cc249841d0dcd1dbe2c88bd089e723f4279840f0a32251c412876f0da520964a384f30a32371c14b8a31128e146441286f0946313cc20785031435251e28f894717a219c430d84290a6e287e2228db4928f1054279433185ae0ee454280d707920cc44a34a1b9836310c6d384aa904b112441248fd89e6104c35048258a3e2092434cc1b088a2e5241fcb6f1725209661485248f6310f41ee47ad964a2ef23d5c43d047d1d7e17483728c87147c3218c41185513ce3d38db10f56186c28f856d0a3e13cc3af47ab8ce22f423d3c5190d4d1e8e576856e8c23184420b479f8a062f5a14cc2990a4a1cd23cec4ab05de2f2461980c9163d12d65e886710c1a0e9c25a467f8046009c094405587220c8c25e8a7106e60154180867e8f1b122c16b878d17251e6e1d38c768f33106c641478d960a0e0a3c5cd8b15ed10761d3841118ed0cb620e832d0805118e183818108c51dde5778b928eeb103c641476f8a0a140c07f827b090e100a32bcd23169918f632b863d18591d7e28f8bbe8b2b1654611856d0c4e13d46de475189462d82056c04301591d2e18888248e8b147c2b442e585ca0dd2397c3271b01178627684f1093e161a0b1c163107d001e2e385e1000d0f56017805e80d7021466e83d500d50f1e1e383748e4b0e9c1da45919b9219c21fdc21904b6092c0f183fb0b0e21a45138c070b222a84331828b074a0e9c284878d0f562f8407f8799157632343d1840f156916461fd877703c61d7c2a6821904b6092c60385870cb6289c43386210b1e0a345c98af70e1a1d94246819316261dd467387711aae1db21fdc72f0432096c1fd8c070cb6198431d824b0b21192620487468b23186419b82d70b22286c6b08a1e8b230b5c6008c2c8b1b307c282874287f7086412d874503be)) (q (ReplayFast.packedGroup 6 0x1f0e02a8bd48f770154544420f80aa083a10ac0550429084602a82108a37015428d47b780aa329227fc4ff0a02140c27e803a8c4b160c31242218a4208823cfc47917611d3e69f89fc891f327c0014383891e0e0a3a0c09701691bee02a820c820f01f408346698672169a002c0cf012e001465a45df8b1e17d40f088cf08d2099a28cc4fd0a060f7209cc741166606141c884bd06460dcc66f83070a3104ae09581388427015410945d9996604a2170c05501b5018620a84110dd900162da860700c2001417045d782fe082463f86fa8b9b039c57a44df970a137a2e3c53308420f5a2e0c239182208f22d3c07510b50bfe17d82ff150507be02a81ef0429168e25385a1836e06f409781468b3f325c11f44e5893e12ec275439f874e0e7a265c4af099511762b182491ae111461c48aed172504de09b8726888336ec55f866887ab0e1c6374389882a19a21bdc95f040626021a5c96713790c3606c891e85bb00bc037801707a909d6299805503d2110209cc1390b821f6a116c07316c902c60fa80b083b7103c02741a3905610c444a416186f62d9a05fc311017d00f6215803c820f0bdc2ce404b85f21672001c00319f6000c186842b085e012c0b0889b02d2056c4204051885e20dc61e88208097076c3e381070006225c560889100fa2bac025833719460144400838910b50146001889715822bac0ed87c700960cdc083889100fa10bc014810d199616642d280510336051441681a310e1076e0018897085a0d2a025c04b0005071606c886082ef139c2c54163885611242278772820f041c0018cfb102d053e0c38ae2820f000c33f8ca2817f10ac272866680ff08b413a404b885a0b7200dc5750841005e62f804a8007220c00d83c50fe2221400187e3021a04443ff881101a2027400187e3022a21b43e18031002e33142d385a30b8e17642e680c101e6086413e82b502ee217441e8cb9187e20a201ec4e108b1006e442801b00061f8c441803781ce333200dc881110e000c3f184230222204200cc5a51985005e0cd81a3034220a4542884e8007005c42e842b085e00640018c97107900664278017038a217200bc01914e6114400b4019802e00642dd842f00361f0c01b8c3d105221b4101810708b9006e00d80190b4a053c01e87d1005e01fc025403d829e02fc00b80190b76058c01e81db08bb204406a87bb0169076e289850101d22b4459d414f80ea3164408407f8336076a00bc59f08ba204400c85a50ffe01fc3e1814f109e02642dd80170169167e00c85a50ffe01fc3e1814f0b3e213a00bc0171986066c3a7414f80ee053c661459f88ba20440fd80e9167511763ff807f0f86006c00c85a5198a066c0a7884f03b7060c04981db09ce222a03fc7ff08ba01fc427859f10da026400c85bb016a07ec1018c9b1051167e074801b011a00642eb80cf11061fc41878ad716c620f40bf882910da0674622407f8036026400c85bb030601fc05a80cf11061fc41878b6280ff10bc61e807e88bb1ffc04c80190b76204406a80b5017f07ec64d807f9052080c436401b817e213c51880bf109e00642eb801b107a01fc2d2845d0f86044c442445d829e330c3ff8451821222120a7c42f0336067c62d8828817f00642eb801b107a01fc2d280bf0fa211443e1802f0096066c542814f105111462178c3d1052006c41e80190bae16ec4368203188a066c22880370ffe026405a80d50e9e2042228c48108ea34841a6810f02261ffc408815181322bba05fc0190bae006c41e807f0b76058c41480bf102203540a88035160e025443682030169054600d883d0032175c03f816302a220a2042c08516b5058e0c180190b4a10bc64d8145187a07ec0cd87c30ffa330c06787ff0f3e1fc205fc0190bae006c41e8829017e05463e1814f90da068c62240bf907e02fc436407f910210bc03f807300f201f442787d10f86204461e883f10da20a405fc19b1889006e0bc8b148033171400c801b04e9006600c87f10b8a2d9a031c06f07a90066031887b0032120c44187d5053e352412d40638032018c42782b11b8a2042031c183003208dc4414019907a177c283847b085e086400c822900c6160444580bf111205a40a7812b105205fc0a280490b0d02fe28385110856081c183831307ad018e1e28882803308642e28018803708b410c80198f6a1fc2003c1690b31000e00180cd01b22d344084003817e00640038167085e006c5428c3d03361f0c2cc85970b4a16840a780030095006e414812b0b3d00660a88219043618ec3f8400782ce10ac179888b0f961fc410d845d0f961fc400d801905e622245af82f90126139c43f83a106b20dac3e88063000e16ca0a8c2450baa114410d87f10fc620a4100812b01ae059c05f888b0f96165c0b185a1033605443db8889087621fc1e488828f9710ac17987cb08ba22223e5cab505f20f2443f45d58a2614041088cc088a31f8c06b8167105204ac0a785a1017e17542cb8451111117562158165111505361798a9316bd02fe0a68829025607144278af9017e20442d087cb0bf21fc205fc5d5029a01b405f87f11602204403880750fa2331c3e14b0180da21a22fcc0dd169905360a6884f038b0acc436414d848a144c2808cc110da084415a881101c62d3205fc245029a02fc2fc824b04a220a461f819b038a) (q (ReplayFast.packedGroup 6 0x7c1d046d38da60a0414586ac86a7324c1a949f7906e06dc104826090f721ec4dd49f184fe330a3d4c12f0f5127ae0488ace9357127c2ae49a183d208424c8ca2b1a16268415c89fa92e30adc15a89ea924f11e423f84ec86f707ec1bd8143924e06c4005814292a725c44c88953130118fe31f89f9055627fa01cc08b123200e24b2c3490b4522e64868939115f259410185b8887722bc21d88b88adf01544d5443b887622ca257c4af0add0c261848303059d27b616b86cc93d30acc4bc46d38da609f435c49b7936e2a5c2118a8c93cb0e641cb802a92eb009c618497192ea0aa4153897092eb260c159897492f7152c5904087810e185226ac4d512f5275e36a81e30d9526f634c81e30d3523862118a7e878f11dc23e84ee8483090427742018402067c38043bd878e0ef23a7c74f11c22622414c413074e20a24bdc4dd0911029e007800d014e26f2267c4cf12f509b624d826c85ff0c4c18784ec84db063413642f985fe0be23a9c24b04a21d4a4e8c31f074e2aa24e6c1cd16b9272e37484110dc5271e14b869a938b0cfc277462d8f5a18b239bc2970e6d26c633e856c86a71b6c1c086e2864b0c941a9445b88b61fec5a183e2864b0c9469a499f810e1fd24cdc2c105ea0b8a46ac0611381230604e8caa90bb2c2411e406180c22174373430d81aa0c32238c54308e10de646a83788fa30354460432b86561f424c9c52f1b5526162548b50883b123420e497381ce26b24b5c3a717290b0e5e382c307c10ef61ba83bd06f3120423d83789257121c0998b1e8e630a5c39844c7898e261248bca5d14720ad44d8491181123242482c9051256245c0fe891092d30ad452348ab93fa22aa4b1c3f5081925861a6811506a10d3623a84810699254e15689729293144c2888cce9257241410181ff138924964a489130b7224aa17cc2f9152123864f4874f056228b246ac3c111090d56191835491172384445485391aa214a48ec20d047d24660d681b3091124064808a25056e27b2484c475090606f2268c47717e911ce2398d9281a71344069470f8dfe09f465d870e920f2c7c1bb4905938e27841008918836b06d45ba42f985fa0be454048d591aa28a41558a1c86f70dec482890703fa2422489c913123a249410089d0922724740ff81fd1225242e2118a66825704ac485491d939624741018a1c91ff05fc130400f8016003a46ac2af056a292a069c8d511fe034c4834853933e26141538992801b003469348238006214c218882285ff0bdc17f48f791ee05b40b989d6801f003c081491f836a06bc09d8c04825725ac4c289530256258a470c91f143a0adc4f2488b92ee25a44c2407180e2222c15a88e0911701f444544d181aa134249bc0570055131e4b884c71319247e15a82b913e124064cd82b513ed23de4e6816f14890dee1bd81ff04022582041c08310d123ce2118a0c90f721ec54e48ed80f201bc47948cd91ee319c46648d581ae03540678936916b247c47648ab92fe27e415a89ee915322ac45a807900e622a245ac8b500de2352455c07500fa01c445544d181b2034448044cf9422108c5034295852a1a62232c4d108ca133a4fec1c317120adc159898e93ab152425f89bd80860052481c0d51205262e0e3868492db33ac00a812d0429240e06789389183034448142dd91820b7446f49698566264a4b3c08d0745101625084048b6f15d42c3435188ea12041a8403386ba00cc2db822a92bf262c4be82b31331249e0d88d20923f05a40b9896891db25b40b3898c91cf07c46a646f1874e1bc2467c3a71041226e29783dc912b23741ae8a02905320a46cf488b80e2239a444c5831b7d221e1458554910b120423d8376800300042cb474b810e03b43a545ad8bfe16b20bdc09719550566574817b02b11c761c0871c882b15941ac8415084223b2441c62d084d22060bd802a90ff29545f98a5e87df2b0c1f7487b88462a3a436c17311dd217620a84130dc116be2d7862290b70eac3f8484f80aa2c0a420c1e104fa099a175c2eb059d1d26493820113a918761d382d70c3a30b2259c02717d912be25984af0e9120fe16382da907b00c40794837830605fc0db482b893e12ec2c184e882b31e6c10781ed02b1177e0378cc28b3b01dc2ce45698a3e104c2b44441882a1102142c2850bbd1d162048bde892b0eac55d84190e8a1252264c4b1070a1322414c46b1b291cee0e3873a9043115c2098bba8f3b115c2098ba08adb104c22b856d0ade189c612479b83d2083a351c17d041d1a0e181836b19d1115e2098683184d0f5e16187e11ac20f5a18dc31b18f22e4a1bec4110d461a7c207832f88560cba02ec1751a85005e409802f002d00e601c805c82ab055422b8b70865f13043cd82ef1836055c0bd87450a1e2e2c1978bc906fa0c440438b3f007d1d1660d879b02f6055c177853109821e741eb84ab0192038458f874506f913262128d590991204658285528fff128c4694045808a0cd23f8c5491ae51e8e234846d0f462bda3cfc12d187917661878b4a8b5f150c2d740e981d2176229ec53f0a7916562098594890b12143cf465581062b3a305c42f0ca9125620c860a886f125421b47e380aa2b423a0c0cf0e81178e04c85e284570bd411547db80aa2b12272c58309c91f461d68da883eb07d46a847cb80aa359a3e3c05517d5) (ReplayFast.packedGroup 6 0x20d46608a8503f6066c3fe85c5000e05ec423807f0fed07162ea883482c705b402385070a22144c23a8501021e100c0e281630452139c1a38041081908a60b68047038a022c44c8bf703a1075659d80ed1131058e2178c3d0376144c10a81d506c2058c43a87b3103907562178c3d0a26085459e41c58a26140428880470a0e043c201816d085e30f424180490c6e10320ddca9f017e22620b6c48308ea05b40dd81bd02920ada0ddc7af008e141c28884830a2614040878403038a06ec0a441c582da144c10a880504b6144402385071b1e08a4308416d838a10bc2418475037a13cc0b641c5808e141c28884830a2610bc280810f080605b427981bb80922a3a0b6c7af0a261f7a042c48308ea06ec23d85070af622943e0882506b9011e1548047010a04440a68c590baa02fc41a4085810a0aa402387a7029b139c0bb804908162d12042c2a9008e021405cc4750a020752042c2a9008e1434039c1771139011e023811302220aa462c85d511fa195a023c2a9010a01245428513008e083c23a85010082215403980db0e9a1ef42ba82a080e70aa40428049150a011c21584750a0201040b284090816215400182d1029a10bc3de8575192e01cc08b8421175e0a8444283d30e9901ce40586a90a26083c1b087bd052610ac0878c5502da01cc1e083c506f2226c28f8757073e217a039c1c510c21f9c43888010fa60ad450880731029011e04280490552060c2a88115021a039459d80b91876011a2a8c085055201240c189fb196607420b6c875103a219441987eb1006049c3ee816d142102160428855055215442c285b70f790686289820f11fa0682042c2a910aa1c3c08a810d01091c3e217870f187a2a4408b470f8aa216142db81830a0e144c2808c4b042a037c43382428b0b11ec23a842b085e13a443b88a713c6227414083c1192e223c39a455188562a7c50f41d580920754020450d81260c3c2a842a98a1a044415484818f2a1eba154c50d10aa0aa428081110856116454487af085633dc151870e85531434088850d00060b4423d8481090611d42178115021a06f41548037197a2584014831305fe10340a28d810b0a20d2154c7af0a1a2154154879599720ada154c48308ea04540de8513085e13cc1548795041e162e37f8870855311d4215845908f613bc2db8611101e2024154880c8a1b162c5f8850d0092162c289842f17ee051410a8d530f5d14362c585070a22144c28685010f7e042408983c510362e3a3dfc58b078a1f140a4890900a622420a4c513085e1efc0a447c588ea1f1442a84830a2608540dc81a08f8b162c2158313040e1eba2c5c4830a2611d4217858b022606f43858211029219fc4118a970566218233fc42b18ea19fc22f470b8a2603a438582148b17162c3d7470f902e18463e2886b1099162e2c580490c221c2c15b46118092209a2c5c7af0c22120c23a858b021e06f43858a931009162e308889d022e11ec23a85b70b0e162c276834718e61032308ca8d113a144c01e8a910c2208446538361105a205a308c89d10aa00f424185b70b0e209c3878b2b021e184420640859972039459d88fd01720214023470f890611d40de8513085e1c3c10881490dfe01ea387c48308ea06f4413870b0e1e2a5a413c513085e13cc3efc21519591efe385821084032034437842310e501ee289821100f60d4400182d110961f7c41387bf128e080442c48318006228c218883090730d44206480b901605cc0b48838901721940b388448f7b1ef4407880b054e2032448c10f12911ee642a86fe83431bfc54b419d833a06843dc442d885e10b420680fd022d1f7606a80d90fb920d600182d1106920b644881270fce20044168099016a16ec2cc816d10c10ade4118a97056e20120eac18309ce0752402c80500052a5e0018827086221d2549c823056e21c2435c7c5056e21aa548c963021e0d42547cb2b08191c2e2178c5a8dff1bfc62b870a8e1f144c10a848308ea06e437f870b0e1e0adc40b41c5838a205a448c00305f62242546cccb102d227e44f889308462062402c805086220720d8c1b117c52a2624f8c0895072a8c675820e924f25d44934a8195ca1e6c11c8531159929ce23d847509d61e5427747318e621cf2533c98b0d490db625e836d19ba13ba52ec5490976271625089c509110fe62a583f894972acc2ba8c38948b094412586aa943b287411e436586ca135251cc347193928c65b98420945712ec25e8420913714cc11f485d86e2110a3aac1b71b5a06f217bc2ef1135001617b80048ea714cc42e439f97961d541cf87528067282450188dd140200cc4aa478988f22dda2e0c5330b811c3627e850307b50c36186870c8ef31de43c4470d930e035c06c890c86bb1c342098704800b0d740024a2580922892514c191171528960c984a708e6134424445a189521682441c7ad11051d5e39a81e30ead16be2d78b7e8f2f090c11e8cb115ad0fbe1f787968eab09441258754863703c418d43b981e234a20c2c3b9030a0b62109c1e90425278e22789e28ef3078c3bc42c98592011250ecd11048525c62e0815b15e607a4121495f867e13523a4c7491445240e4af897114460ae44fa47d18fa2240c4864a1197d2178a097c12f0f6d0d4600182d106a1283614a869a940f05fc11c49fb8a262a1410a43a1804e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c02d8337033613540988caf0bf2048419f8343003a006c1e284df00f50076241800b032622b40fc84a906ae02e402d8b13037613540fb8b29026217e40908343067e102c18b8293175e03c431b812d002600740ef8061043a1acc37686e10dd612dc038421d87da189c33a84570dee221c35d41df995e35a43ea8a45019728fc2118a34803b2ca42fc805b0242102c0fc8caf03760cdc0cd807b0bf222a42c38caf033635a40658027019a1184271801c80f7243c45d89af12de26d44c782fb02ce035c244401d916a269c16c801d16d20bc42ff88b1087601ec459413189060d5c0dd800b032622b40fc84a901721354594805b02620cfc09088fb091e2d4a098c48306ae06ec25484d51652016c0988121064a009c5a641318262120c4568b29175e064c31b812d16260d5c0dd80f103ee102c084821d03be06ec123842111a9091e6b48a45131d077e594805b03bd087624188ad02120d5c2058b13048e06ec10e41319626120c1ab81bb0016064c45681f9095202e426a805b0246048419f813105ba08766a9887b043a108216ec05b0246048420582478b0e08766b4825a8263048c02d8483115a2ca45d7819306ae2c4c0dd84d50242102c0fb80f10c6e04b409881df8036161c0cd8d6905ba1b2437286b90dd6091c0ef8411127e276c10e85ae85bb0b7427182d90ede0ccc36242dd883a0b7423a86c685bb0a2c12382dc883b1acc35b841d0d6104c624183570376064c26a812300b6048431b812d0262136226fca41056a299226cc40b0a36226c2a68743161605245228a4089ab22b4594805b03f2043405e87d91a2a009c1a78c95091f139c54d448991da2da21abc47d090622b459481930c6e004c0be8b1300b612245e1835702121f5c16d878f09a633c424744d389760762247c42103b2135c43d44899652064c31b817d012613640ec41f983f203dc5d3448380b6064c62e448187f61d6a201c293080511ee24f8583182906c626982a88117022c0d8447993e220f223ac48d0d861b04208878a889317dc39641a589362e7c2f481a4885f12ec64442718a9a064c04282710c9a2ba41648442885b2e9c3208ab288570164096871b12d9100e07888ce87f3104c44143cf85022e041f441bd939a128c0c98d01037a060449b43cb9a3a240a1e1c29317b21a121cfc5b912690de60c98ba7021e36421bbc0551a0d0db625180be86cf117c2744365963e1d7c00a4361821a352218dc05503d6068460183a506350d7639d86f886a31b340f186be81df08fc07788808007000c1fc434d80060d9219cc00313890b8e0018a5c856f000c4af4039800600e2118c00304610aa600189188543000c26a4299800625ea13ac0030add029e00180a68483000c12041b5800606d2119c003123d08a600189d48447000c42d421b8006137a10bc00318c1082600187f08403000c13a41d580061b72035c00300d502b600180ac838b000c6e141bb800619e20d5c0031b2d010e00180428347000c67341a180061f0a0cec00306cd061600182228077000c01d417b80060f3a0bbc003046505c60018c1c82db000c3dd4165800630da0b1c00316b100fe001803e8147000c051415d8006085a0a6c0030795052600183c2817f000c56d40b9800626ca042c003091101fe001851680f70b041714073800612f423c848706da0dda038c28b0f4614f2037c527053101460728209167501260108184802f01bc00b404783561ea201ec07d00e1001e09189008007011c001803d01d611ec23a83e3169a0bfa001caa1000e228401e80eb00060b441f1830f069a123a01ec0071032049c023800305a21fec5fb88c5009200ac3fc830f111a224c44f83c50fe60344028834d00790146001800711420bf41c0833904561f24304859702e205bc02888510f3e20ba01ec003000e228417e8819024e11ec23a842f007a13b403d814519e601cc0cd87c91972219c4058b6880f7000c00382d10f4101ce0038cf3024101260018007118a228417e842b085e033407380ed01c21fa443187f3012e05cc5cc8219043605744214047800e225a01ec42b089e11243c9400788ea10ac2808047000e00f40888073009201045428165100a053441880030846068a039c007007a01ec01b807280f7001c08a8084807b001c0888007090201ec003804708ea14044b98041007a226203dc007022201ec240800680f701ec042803d00fd021628985010a22011c2838007021a100c41c407f80f6120c23a8007037a10bc279842b08b2215423d851314e613bc10780370b1501ee08a8007800e01ec03f80490cad01fe03d800700fe021442a8c590baa0682042c07f00f6001c02385070a22144c28080bf06a20424201840c80f7001c289842b00f6012408980850292208c10a8a97033a102c05c83610e0e112c38040b980921c2a042c67f000d01ee241851308ea01fc0de807b029208543dc8a9680f7120c23a807f037a001c289842f09e60854042803d190e1ee403d40858a26120c23a807f037a10bc27982150856116400380470a0e14442808a730212100c042407f8226001e02384750a0205b4003804900822a144fd807f06c22154023814d0d5a1a1c13f820080ff01244fd80b903a9001e023816d02c6001c0bb83510859001e0dd81c50376000c40f87ed114e1f3409380d505fa) (ReplayFast.packedGroup 6 0x10240b08325016e244c1c0869c816f0cfc35740338a0a13f40df80331239029660f85050a0613f44d58409094e2c745fc84450a8e062c2438193032a064418085f103622734019823f047a10f41518485059e320400a840f016e07d40788293064a0e9c60786230c52183430d85fb076a27b4052826e864b058421486d88067037405380328603307c09789ab06c206da16ac3570aca0564152835f05aa34cc205805b179e0c9400e84fd0a0616ac1a880a91a122f5c1cb84e7060203e42d080250a810d46210806114fd0b561ab8565054a0564253854705aa064c6a3842d03ee33640878a25037e07340a342d586ae15942d582a505aa0d2412d8a4514590b5620483570aca16ac16a83570f3a0d421afc3570aca0a946df8b4104b616ac5228a2e86af05641ab8d83051e275a1abc159094e0d5c2c18645097622246648a8919022c74282835f053d0d8608988aa86bf292c1b6864d06f203ec0e6814700261f9419a43578d96275c6a383fa85af0b5c2258a630ef90d5612b81410f350d3e3b8876d1aba1d921a1c15505ce1f2c13a89cd00560ebc1d6805711a50cfe225837d15950cce2538547068209d41d7842b17150cc6198879d156e1d82198c76708821d8a194c51f1916309a13ac53304e90c962058ce28647137c4dd42e397e203a451e415982b21ba414784091b0a0c8a0acc15905c60c9436881e30d8e14b436d8d5d15321b8c32f840f15950c960ac8d3308160c8e36886b704fa09446b642e385c6056436d86f50e6e1e720acc15901e22a6461c4159953230e419184a70a8e36fc2ae8b1d1682043c1f7829d144a1b1c12d846118d6092c0ac43238aca16245a0840318710bd617a8c6d00b6102c2538c6b06490bd602d840b16562594226871e85e3028c05e42ef81ba23e2171c58916390696143818d03490b7602c8b8a849312ec1b6404185de0102120c0e10bb105661f18a408133131404c41538a4609246b888868157056405585750ae61dd2055c4a109761524217852b0156090468e85db007e29c45538d7702b210bc120852b034207ac2a48055075e12ec2508b8d010a2c3c122858302a634940998059088a04d439386c90d26148c24b892c82a707ac02a8ae902a6312a160c8f314090906055852b097606840ac81eb00aa12842a48b8d075a068c042832904820b9c16d89851a921f1c085810d15060d3c2708d24848307ac02a8b8d0f8e09046bb83d90046009c181812906c226da120c1eb00aa2e3407385cd1a9204340858ccd069d02ae29584bb0b020684217863b015632bc3e341d194ea23844d1415983d6090425d852b00aa15244c28d2315fa053461081d11a32110c0ac85d0848312ec61081eb00aa12842a484eb09de0c441cc8afd0a562e341048c03029a021412082e3075a010c26882c11506083c2218ade8583061c5f7814f0241074625d81eb184226142508d231a32083c0be81d113ca008c1b342bb898a2a643f2416f92fa05bc4bb42af89760212154c62d08490a0e58d842084cb2c642a94247893214e457b421d89622bc20efc11d1b6e04820b0c6e112d61b5a020c041095603846b54041983626b41df850f18360c4c260801f01ce01041b9837508ee00fa020c5031836125421c81df190a138426d82df008210344998a871516253c17a82c102c1077e6988c1a838b074c686802e83770aec3198aae82df108c4bc41699aaa0cc206bc32301ad012602481d88273016c1aa40d78952021206ac4a9010a065451440738a8e102c20281a3072204e41808072818319dc2aa40b9855e0ab44cc8b4d13e9027e5fb81468133071c0e9802e8113151c24f81c4810705ec1ef406d83f6098202fc2b3005d012e101874080670b8408b402f8096246c019897f00be00bc49d8b67043e171450981090b4a16ec2e7811312aa27e445f85e3107a27bc14186550bbe2372025c033048e25fa019c0891412108c5098a150106283c0988a17013224ec0198955021a246c03688bf00ea02e41e08b671406172402580d50c7d0226507812319a222aa036ca1303be00ce0788a0f017201b404180ed013224ec04e83e315ea32dc1878a01140600cc0618a090582019c2e483590c0e20ea036ca0f10ae027c0738089127601b44f783e3141e0bcc1878313141221b450b406d90ae283c04f80891276027445f80b901ae27e401482f3061e0c4c0368a09142e0304477816f02d208644e4894b13b1035e5d58a0e813f03c46ad4099941e03841f183c5061e2342044c0e70c76027c06d8ae7077e09d2036c5c50b4a173c0364083824622aa036c07508f100ce187830b060a00ca02fc02f1276027404b81bb12a900be01782a912a900be06e8083005e21a447c8a0900be091c48d8c75189227bc06b806d11ba31342d985bd043a27e202fc8dd06be22541e98a14805f020c46e89ff048e246c06e812900da022445f802f0552255404c89f904ca03cc2e985b500bd0aa60848a12848f0444509422f82e6012a10ecd3d0bc6080c4f7838b1391077e08789548377041448d413181da26b206ac16f02d227244ec822715d102e642b80d901a2035450789ef1276246c31d809f045e089427f83bf00fd01ee45e88db13be184c4ee4071915a153458f82a909860a9200ec4830016064c45681f909520d5c05c81bb03ee2ca45d78637025a)) (q (ReplayFast.packedGroup 6 0x12c01e840f00c20e342998c4707b206441b180848097102453c403d80a600042c184a70a8e29ec4a284210a660d6401d84ed14f201ac08788eb0eba256201dc369069a28a41ee400b85aa14cc0ac80110b060b5401e8043048a002c2ac840900660004253819b0a8e00ec08b80f1015a2c9c1b68a2502e20a4c62782cd008a139c03583a506b20b14025840f00ca0fac41086230de6186c32e406586521bb2025c04b00ca108c4d488d70c2622da032c8f1002e231a025c8cb002e23d201dc0e50bae27dc051803b139a06fc27387e116aa0b2c18a404398b227ac2f0403d8b06002c2ac84a70a8e00f41518239008614c465f815702ba02542538043041a06fc0ca8d1280872b7458b403d8b06002c2ac84a703e210b41b6864d0a6607c40b8823f025a2c32005c4a706922f7c27e8505001608f411f82a3041a2df2005c0e9001500ce2c18d330816016c5e7801d09fa1414151823d01d220dc005c7cf0241000601983e3199a0c2c000840b17a500062a384a700660f8c17f8bf700d60b9c3fd87f9199a14cc2c180011aa601546c281e904ea05241d683af06ea2d540428333008a002c6a482a312e100062a384a700660f8c17f8bf700d60c2c17387fb0ff233342998bf10b0608642e082a3051e07e40f8842d06da03ec11f859f025a004c3cd864d066a02f41ac80d3000100ce2998bf117ee160c10c84a70a8e033407680e70066004c005819103e6012c3a98085047e139c035812d054618dc147864d00ca0cd41ac800107820d2c59784231249000647b82f9069600044e98a53086229a2000c2b5007a238c000893c8067039c076802717e21fec5fb8583094e008c02d8033073a306c02181f9163e0db2021c2a30b8100ce0298b8b00b614cc3fd8bf7094e151c276803900660a8c2e0875305da32fa019c28f03f210b405b8b1f0591008e29985470242045c2048559008602b45c5816480230b540ac84a70a8e00cc2c184e109c6008c5fb8bf1135a0384073853301da012c0088a2512ca02c408b404b832207cc6a281b88023014c02d85330ff62fdc5c5804b0022029c2828745016e344c2e540b787c210842428088814f129c2a3807f047e1edc21e8ad50a160b3a025c753002a07e4151402382b200cc27182d5094e151c02583b3004609d406480a5875a2e2c02987fe8047138c253834103d20de41d983550f96361402a85830a8e025405280a7004614cc056402386aa045c56780230686117a053c37900ae00ac22a82a30a662872052c11513ed02561518a808097056401982d5012a029405b815905aa00cc2c184e3012a0294053804b0163138c2c184a70a8e10242ac810f015a36440db85310546060456e8238814f10b429980a7060e0f7428a8d38814f02dc20584a7014e1d5405b8115016102de29980b68163014c02b853305be02c405bcbdf0a0a1eac28c40b18a661024089842101de02be1958b08814f14cc1ec83db0a2a1eaa052c4e309c2160c253854701d232c4659814f014a029c08d81170816014c057853307b20f6c62382cb087a081c0c88b1b066a0212057c053029e07d421082df040e0cac14181570029029e0748cb11966053c05284a7014e36440dc810f17be26dc37d8283040d029e2538547008603a46588cb3029e02940c9800d02060a8c58480af040e14c43d88242814b129c3a2840909fa140c08d89b7040e03e400183dd05da2d5204ac80702b200cc27184e10b060b542538095051e1d1420480a909fa140c2828ad5054608ec106843d0a1606e41678401032203f204ac1590066138c04a8c7501ba02dc09440958a8e129c01980db0096029c0ac84e309c2160c16a811b022e102c2ac8053012a296403d89e905720b0204ac421079a075456a832a80f7032c4c3404b82b2138c16a81f106f2298450582b3147900ce16a8159094e066c2a78547135636fc60f8b1d17f2102428281b10066009c01482f319620c4c1888307025213bc5208a6510f601ac28c82e1061a012c1318d99164e1934210823501160d6403d85fd05220ad40ff890e80f722a42cd816700f5012e60f89ab05c2151c253802909de01ac0d88027025229946df8cb11482102458e8bf90336029c08b8cf300960a8c1538a7c809725741868a651482191449882350bc616fc15a825311b204ac11689ae806706c44d584091b7e00cc0748d53030e053c1038b6d014a17c443d804b1b322c9c1138282809736fc01980e91aa6061c0d8814f040e2db405285f110f629942a384a700d6307c28189ab08122c7422282190162045c007800d0086005404a82f710f6103c4a687d112621ed42e285a50b76012c05a827d018a18f446640c58f0210a43c340b1840e014c0d6810f02860ec406280b114622b644c940a58362307c28184a7163a2fe46df89ab0a8e0ffc2d1839d021e02c4052850b03720bac5aa40a5825e05840da40338362029401941b19b7e00840e780b780ae168a052cc1f0a0a13f44d584091b7e129c6cc864d085a0de40de820d030204242f8823f08be0384141887a8067129c2a380a5010a307c28189ab08122c746df80b702c227340198115021e03120b0c3ff03720d8c106818119ea117a062c1cd139a050c22f83b1185e031405840b7894e151c05289ab08122c7460f8dbf088a367427789cd006604546df8b1d0286) (ReplayFast.packedGroup 6 0x12fc00885ef19b232a40108ae1041a0f4416c4011894e000c00580071ad200740c9828f0a8e0044525810f144a06fc0be801b18ca2f6200dc4bf017e14a41388ae910b9004625380030016001c25f85291ad207e41478001098a151c2c08011144a2b84029810f15d222b44c94011897e14a400e819303f201242308057011e02f40df811715d22c6c13840078006002c6b4825b003a064c0fc8001098a129c00d800719fe06fc089810f14962acc0388c6b08c20e6c1f180108037002c0018d69003a000426284a70bde33642f985750036008663584610b622d341f189b6800f000c0058d6904b600740c98001098a151c0038bd904f604240878a2518d611842d8866707c600442628ca91482299415a844f13850046522807a800f002c0018d69000231940be8c75000d002e00084c50c02002c0018001098a043c2c48c388017000c0fc8001098a151c5128461017a31ac0c984a7037e05f4015808f022e024c0e1800b0b121fec1068b4110f60044149840f095e1a04315844f0916132a00dcb83000f131422c825b148a113c003898c8017000c005858d082e0002005c0030002131425381f1001604d4010400b8002000c00d842d01e2007414784c50a8e18040878a250386002a00dc003085a000426285470046006c0e18a25021e1802011c00303e2000426284a700431934300401b800610b41068011800600741478001098a16243008283005e042463584610b620f8c43d400b895a002c3c88d1b088e1e92005c4370dbd000e00580110006000420484c51532013c207848b089e13243f2873e802317bc007c001001b131454c40038016000c00084c50c921802005c00b00060004262800d0c02102c39e400d87ca0004262800f00021314253840b00b60bd46968139071e0b6c006811d023e038c47c400f953234bc3f28738801710cc0004003800610240008565098a1802001c0010006112439940038826190a000c15905aa000400184bd0976135c4d58dbf08120184210800b01be17e40eb400b897a12ec26b89ab0812108460f81cd0a0613f425e84b900160f6c1f0815b060a1c0a001c4bd097212ec2398cef00ba000c299800b17be1d140878421085a0a8c12182390a2a363a005c5330976140c282889b0486363c151828f1455000e239805300ae33bc25e84bb094e151c0638129000610240878061084210b400583b3171609d2005c2a300162fdc0bf89908017031c1308902800711cc02b80c7025212e4677805d097a12ec1a48bdf0a0a23fc299823b05460a3c03084211205000616a8159094e004400085330192031c00182ef001626ac1a48bdf1992139c66680db0a06141400d805b00ae014c56a800f032206e409d812d04c200ac11d830307260a8c14785c6801f0054195839d0052051c007400b82b20b540088001000603242538547001600841d980a504e900866d78559018e3334272840908160bbc0648533094e151c06d801b00a6043c21682a300422e2c10b817716e2008c0d78189001d008e2a3808501122e142e34021802606440f980850372083419a823304c208ea00dc4a71b220644011400f836e06e4285805700a606445aa802b17160c22005c00102b20b54008800305de073427382411b7e037c1914003818e03242538547105613b427481cd00d62d344e68003078a0f4c1e6831504ea036c00584090ab2108430589068017129c2a3812100b60b1401c4003818e2d342a384a700d603241728003069226dc06d80df03be016c005828f0546003c4298423131207441538996801f0a8c0078731138e245c1c086e6801f29dc47089a480170d244db81df00b63624593829300c2050c005837b165a1d22005c061069e309c33e86210661000e17285330a8e102c204855900c2000c0bd807f077e0f5c18a400383d2089406d89a10ab2102420585470006002c007807b056a26e2007c3c9077e0dd40b28231069e271c20a86b08017031c52c8a23077e02e41188a4e800726842ac8547000629643a483bf0c16051a001c5590a66151c001807b12420efc101807f18ca273a001c1ff03fa24bc48a83bf0c16027a000c01105aa056425380011b7e307c58e84e9036213f4282800b000608f44ba8d530e1a0da428c400b983e06c425384e9163a002c3f28615073a0c0c28c400b9b5e151c25384e9183e141428184fd135636fc15181930c9a083411f8b711aa6086c1ee400180220b540ac85470b0600cc0008029004207342f0839d00160a8c51281cd03f208cc680400b8b0607342f084a7005200cc010839d039a003c0dc819105be002c0aa804a801f05d4503400b906e06dc0ba8238800713f428287968003056416a80110002160c005803d00062f7c087842d02be160c5ef810f022a044c3a28053000208642538547001e006c299803b09da022c4868939115e265200dc58300021d140078219094e151c29983db07b207d4174851516aa0ccc0418085041a0d8c45c8a58801f108403089b88007015c0198583094e13f428280550ab2006c0af8243047a1e5c02187cf02361c340078003157a06b4493400f801e366c210401b851e2c9c00d836c807b00042c1803d051e2c9c216836d021e2f7c00dc70d0a320dc400d403d8b06057c01e8065938e1aa2025c0530a6602bc50e403d80a600042c184a70a8e))) (q (q (ReplayFast.packedGroup 6 0x28dc4c0874f084615d4521405d8b06000402cca6713cd013600080571992074a016c05703f6096c2968cb3196200046a9805d005a160c25d863516b6089c272804d00b20e742058a9a80b3096c658836919ea081a016c05d03f6015c0008251005a2cf46a980e9004215d44f9805905622932016c1fb04b6015c13e802d15322ee202ec1fb00ae096c2968cb300022c445338b5b153200ba02cc9811aa6265202bc6a904a21bc42fb86a1051e1a6a029c1d314ce00ba028c52f03420ea400f404d878e1e2424f8056809713140e94047944615d450c404583da016409f820f02f20dda01bc4b10e5500ae082802a8067254c4c182ab05622782015c1eb08a500a628f8413006a0e9c37881dd0f5a091410886171a7500961c3871c802700940f5800300261e2413d8c7d0a9a2a6c43d805d12c5009600981eb000613c44b981310421004e00981eb00da00940738029021a09ec1058db28053009400181eb00aa15340a4872e804b009454d402783d6040402a854d04ee09ec4568c8d090e01342bb807e804b004c0f5806d00aa00940288377021a014a012c01303d62ff40f58047041d004e0f5821100da000c02a8025097618e4013825f0bb6348c251801309d22b4c22f402783d608440368d031a46097a012c1eb042a00940458116804b07ac108806d00aa00945e68ab91a46239c12f402598fa15341398025004e2a6c1fa84210346258a013c00310f60096152854d00aa07ac0368211004a0eac0018baf0066052468f81fb043201841cf8950804b061411b4003806e07ac02a8003151202ac25d8209044614ac1d6840d171a300c67c8013003e00943e3863b004e015c0228363083e0f62013c1eb00aa000c10480ab0a56300c25d8223171a33e4009801f1512103401287c7020a01ac26e88aa804b34740bf85db17de2b8c5c3401f83d6015410784630095004e0f5805506da2c3409f846700b1000e0018013094607ac012827b003e153427382a11a020ecc6c88141161a0234085802b04ea176c108401383d6009413d8ab9003e00dc02a854d00260e541cc802709ba0a842c3856107ee1084164804507b20eb41188aa4804f00dc0128013073231f40f5827b01fe01a2009c0130007009c63e81eb004a09ec00f803700aa153413a81ab000601c409e802880e32794034c40d1535000e2a6827503d609ec55c8003009704cc014c0fb1715009e0128d4e8027153401281eb04f6007c26e82a100aa161c2b082b700260e4c015807100d224ac09e808880270fdc1ce804500520434009814504290096012805511ce0a945fd8199032e2e2c243801f03d603dc00a830900960244013802a809706640cb8bfb01ee005407f801f00aa239c55281eb1716121c01b854d00960e4469980610842161c31f89c080970c2402a8075029a108402582ce80eb0f64174806107960e72013c105004e1f8a034c0a103de009e0bf8210804b07ac049806d1b65007e00f802703d601d40728069042a353c0128193032e051203ac0bb0f8d00de0f5803719a20842038c17902ea083a036c1830d4501ae0498be280d3095c12c802a80cf13141d040638fca1daa02ec3f514560ce202bc549055d014e2998c02809f1bfc010404d87e2192a025c39117e5012602a81851341010e1008c0a807b143c06a4039930a007201ac543105100ce0a483bc8063148c22e402d8d5a1b4c14480010d11008e2c3852b0afd008653280210072250c01889290046009c01483050626295c5358b6714de297c01c8943006224a406785c50b9216ec016822f144e01b43a0402d80fa01e4021899c804707044ce80311252008452f80391286025c06780c3043e17240fd842314da0f0452b8107049a35ba010c039128600c4187802112ae008c0168123022e28e41a38359006a1d74474402d861e07044ce4023804200c447d811a804300844ce8023005a00f4461402d866e00e44a180311252025c06780c30b92181c2e285a500ea319c02688e9005a29ac1a28a5519da0d641b5822b14ad008e01c8943006224a404b80cf0186172430385b500660c3c011803d1186018c4748b970d06021c57e8a5706b208ac5358a55081a0b0c07f85330b560a7c528403d821e29aa011c30f12ce0e6c4cf88c306b2008a019cb1d0072250c0188929012e033c18783e301d6030c2e1821f01da289c4ce87fb06fe1fd443f89ab021e230c03a88ab049a17c42cb82fd14dd00c60198a6514d6267401c8943021a255c04e803d0782295c20780d1118217142e481150b4a173c30388c30062169c66280f501e60cdc24e818d1ac22954115899b0cd211c4318403d933a0124536403994ca038401e899d007229b42118ccd14bd01262118a5f006e299201ec03d14c9003e0e481c7001d010e08988c2807b244401e802112ae230c01883c914ae00e4536835b0086295411585ad10f9010e06e8af4807b23ec52f403b8336026201cc3c514c900d601a811314d500d601c8c55010200d4034803b133e299201dc02f06de36bc532874b13f900e662a8879035a06cc0ce8066806704445354023902623a2010c10914d5006e12781250579006614b818d04fe15aa008c557026e081429a84fa801f00642cc400b8b120712003c5831531000600084a7001e3052001c2270f35000600084c50006007400580070a52) (ReplayFast.packedGroup 6 0xff2002c28b0072002c394802f051a0a2c01380390086002c01481f9006e15340f58d03179a0014026801f009e01142ed8d1d0056005416f801306560e8c210872e80531c0438980290e2d002e02180370072009c028800b003e00d4523865700bd002e146802700a200bc02481eb0086091402b8bfb157207dc07880fb01ee11fc00583c300a5002e02c840f00c2104c1b28003001501663bb867a80af091414980530b2a1a52029c7470a3e11443378c530e322ac43904051805e009c01c8043006e0124681804d03d600145e6854d003e013c2ed82df1739013e02a8185044e0b72026c7c7003e041401a4049808600dc026828b004e1cb41458b930cd62aac017804f164e0a4c024404f805e064c12d804f05260aac1538279131e0424523404f85162e4c3358aab009315b435d404385160a340218687005e0124021852b004e0a3418d868c8093010c01c828d0d15010e021828b00721abc145802f1ad21aac2c88b92808700bc6b4852b03d606840228005171500e6017804303d6013c0c984a903f200e431b8005165611f40a0813f002a012429584d303420b1c6474049832618dc0a0803908fa2cac5e684a91a06153401b8d470f962d340098c6b03b2024c6478bc3107e0434024404f805e010c02780ab1532014a027c043004e0a34346828d00521a52021c28b005e0074021404b839e1d42013c02f16260a2c01386af005e03fc0278ba703e2009c025828b090200bc027862f004e2f9407f8c8d07e60fc4145832d0af20db435b878d0e55013e013804d8516010e1468686804f00bc5f280ff004e010a025c02f0aca010c145828d0d0e159401780ff085900d64b489be80032124000402f85021a6a00cc19f003100b61ea8b92800331cc000802f006a09ac016400198e6012c000804d0d821af401886c2809b092c291843f0bba1b3a020c58f0aa900c618f83a7079d000602080010ae61dd45228c7304b600c401c801f144228b41718d1680631a5c34c80310d0900060008040809701042078000808314ac2be4023806e0082000c001004500de0008586806b0004372402f80021b22016c0010dd5007e000840c803301dc5b5400980021a9a003c001009d001607d8ba68003000400f8d33005d000601a802d003e000400380090e2a00142c18c7d0e01001e01680070fc90026016801f003211ec0008009000a01043824019806a007c00080090e4600644e5861e806b007c0178d330866007c00086f8805b00b4025801f005200be00080050d0d00b600f80010df9007e0178005006a1aa400f802f1a66001401a80370a42148c026802d0b0601ca016c2bb0eb200b43b9404d803e00bc2058d33000a00d401b851d009a1adc69786b0809b160c5888a9b081e0f144a7821f13a21ac201bc40b074e129402686610cb6198c31586210c3214246ab872505a21aa401b83e91a0a109201bc0051a66102c252840f006e2ce4202837f0d6e071c2278464806f0014640876b006e34aa026c04d0a6e11140028d331a5e1da41bf86a910561ada026cd33009a14dc3548445000a306c3f286b50b0610d435b404d800a34cc3584035874e1bc428f8413006a0fe43d682a901b2185c32c807d0e4a0edc29b82fb013602d40b98be8805f007c699802e803f007c025c0090d4100be00280090e59007e017833f003d01066ae86b0803f00bc025804d00a211ec00f844b0e6a01040f1877a803f012c028802f0a56015c00f4051805e012c014804d074e0b5a00fc05503d606845c6801f18050136017804b0052014402c829f009901666ae81690ef1014602a81eb166e0144427810d0fb6015e09a861c80a301540f585291806015c02a8a89097e0004139805080af07ac02a8ad31766335c6d181f717f6156c07b8228809b001c5a7404b809600bc2098aca8097012c01780050902001c6ae80630a561892025c02f0d5201061c3861f000e076a017c02f000a1abc014805500821e140038a890fca1e0c697877e808309fc01080070e7900be00286af008200bc014873c805f07ac02a80010a562a24104877518062e340e9835d053a00ac07d810d003e2e2c3e3813d046e097c259802f0aea0b040b7404183d601540008d8d0682213c66a8cd7093e15d414e802b03a60d742678be71415009626180d68033009438883850e29002600c80411afe0014000828f00961ac434386ad0012360c35b4009831a09fc2a284b1070a071c57f84910c8e193c2fa85e504ba164c5ee82670ca60c6418e8321057e079c0f280090b4d012e2af8019851e00040208d7b00321a5436a85eb0d7500661478001008235fc00286870d5a1ac400c83890d5e19f41dc88c880830a3c03282930812334a019cbe51b0e03fc1f9866c805b107c197400580ae094401680330816001c5208bf10ff6263c3f281270c2a28ec21183531492127c25d8b7309de20ac1e283c102c625cc4a08a3311ca00144914033805a013401982510002012c4c589e68067016402684c5005a000402b825103f62fc45fb845b0066052c2ba848b1832240c020888b0846131a020c4c506fe33343cc822101ce010434781c7120901660168251148d01360168251148e0174026802d0002015c128858300b2160c34882510f32107c02086650ddd0176026802d0002015c1288a470b061a44144805d17e2)) (q (ReplayFast.packedGroup 5 0x1044211801706790036008800b8d2e000e003802b001600240028003132e2fc453040038016000c00480050026296c29581a112160eec530400b80120014003802303d601540058223003d001e003869a801700ac02140078026001c00586a0800f0024003840f001a00c434f400d883e001e01380070d0a0024002800f001a05b41d280150d3e124c54a4015874a002400284c30aaa19ac5928afb07d21a7418b803c801b001c3428027001e1a5c00a800d0d3d00560048005000e1a14013800f018217ec2aa866b164a14b43f78293108211bc556400f801214b4002853f06fa104434f87ef0526003c34b81e10aaa0ff433883e71825003e0b684110d3e00241d683af16aa009425a869c801b00c4004400b80120034013852d007600240058c690cd62b2433b85930ce618ac307848d03c207ec2a580070d0a001400a8bb7108203c40c5846d08de006c007869d0152016c203802517ae019c01c850305e20462007c48d070e1334016833b067a072c0074015801231a433885ed0ce618ac24681e1000a0a4c6bc869f043a0a6c1568d750d3a326400a400b8076001c3428029006e002c1498c728017002c0048005050a180c00d85550ce619c4335860f0bda2b24420818b08d2063c020869f0d3a091c1698ac704a22dec00c8034801700dc01781e100120c9c203800b0ca100a601d81e10012098c03282850cfa1aa42b880290d3d00ee01382010d2d003e17e800e8053002c55d402784c626f2003c00700270024006c0130d51001e00487090d3200a400480050aaa19c430d860d0ce6179c00381fb031a126c29683b5076e02cc0068037004e13dc0f385370a7605cc17e824504aa084c05a81350b7e06942ce81a8804f00142aa86750a1219cc2f3818d0936009c5a382930b02103c1328427056205440d385bf0b5219a2006c00d007500a6004800704c60e9427c816d141a2d1a003c6970336098c00480070ac619ac5928ac912b60a4c14a800d006e1814424841b0051004612880090d0a158c338861b000a14fc29d84f509ee0042015c4c50055012602586a4808b0924352400380061a92021c0ab0d49010614c86a4807313145a9403789761a92017c4a30d4900ae015802e806b00140dd40258a920092017ca99004100660b58018805700140044027850e09b200ac48d10220e0a009c0270d422f443358b2515560054009856880531a846ab869e804f009c5e8866b155603fc55d83890d3d009e6d88027138e001429285710aaa19ac564869f0756106455d8a1b01e21cd403782690d8a080435a40278aca01943508015800a01044d8401388d6159c556400b81e2) (q (ReplayFast.packedGroup 1 0x1c0c9819b0a9a000c004800504a2096c0098037008a0c5c00e80330042012401f815311be1b0c35f8bd1093219cc33b860f0b2600041498047057a) (ReplayFast.packedGroup 0 0x16002400280010046001c0f88d4100190006015800d005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18441 : (runProg 6 (evenMask 217) (s18441,get4 s18441 0) p18441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h46 h48 h64 h78 h79 h87 h94 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4053 u15 15) u23 23) u79 79) u87 87)
  have u66 := (R (R (R (R Z4054 u15 15) u23 23) u79 79) u87 87)
  have u3 := (R (R (R (R Z4055 u15 15) u23 23) u79 79) u87 87)
  have u67 := (R (R (R (R Z4056 u15 15) u23 23) u79 79) u87 87)
  have u42 := (R (R (R (R (R Z4927 u15 15) u23 23) u79 79) u87 87) u106 106)
  have u50 := (R (R (R (R (R Z4931 u15 15) u23 23) u79 79) u87 87) u114 114)
  have u60 := (R (R (R (R (R Z4934 u15 15) u23 23) u79 79) u87 87) u124 124)
  have u44 := (R u60 (R u48 (R u42 Z2254 42) 48) 60)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u60 (R u57 (R u50 Z2948 50) 57) 60)
  have good : Claims4 f s18441 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6274 u44 44),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1302,(R Z7666 u64 64),Z1302,Z1302⟩,Z2346,Z3613⟩,⟨⟨(R u68 Z361 68),Z6606,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1504 32),Z7797,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2747 117),Z3884⟩,⟨⟨Z645,Z7042,Z645,Z645⟩,(R u68 Z1848 68),(R u121 Z2932 121),Z5076⟩,⟨⟨(R u68 Z1012 68),(R Z7434 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u48 Z2032 48),Z3263,Z5524⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6350,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1364,(R (R Z7693 u46 46) u94 94),Z1364,Z1364⟩,(R (R Z2451 u79 79) u112 112),Z3735⟩,⟨⟨(R u65 Z418 65),(R Z6694 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7852 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2782 117),(R (R (R (R Z4929 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z7125,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R u53 Z1887 53),(R u60 (R u57 Z3001 57) 60),Z5167⟩,⟨⟨Z1090,(R Z7456 u44 44),Z1090,Z1090⟩,(R Z2081 u112 112),Z3359,Z5749⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6430 u44 44),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1392,(R (R Z7726 u44 44) u64 64),Z1392,Z1392⟩,Z2661,Z3803⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z6829 u94 94),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u1 Z1663 1),(R u117 Z2844 117),(R (R Z4955 u15 15) u79 79)⟩,⟨⟨Z901,(R Z7247 u64 64),Z901,Z901⟩,Z1954,(R u57 (R u53 Z3116 53) 57),(R (R Z5266 u23 23) u87 87)⟩,⟨⟨(R Z1128 u94 94),(R Z7487 u64 64),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2220 107),Z3418,Z5994⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R Z6514 u44 44),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z7759 u44 44) u46 46) u94 94),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R Z2717 u124 124),Z3862⟩,⟨⟨(R u68 Z581 68),Z6986,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1787 u3 3) u43 43),Z2902,(R (R Z5004 u15 15) u79 79)⟩,⟨⟨Z970,(R Z7401 u94 94),Z970,Z970⟩,Z1995,(R Z3208 u94 94),Z5352⟩,⟨⟨(R u57 Z1242 57),(R Z7633 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2241 107),Z3501,Z6134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6302,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1328,(R Z7677 u64 64),Z1328,Z1328⟩,(R u78 Z2384 78),Z3642⟩,⟨⟨(R u68 Z371 68),Z6622,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1511 32),(R Z7822 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u117 Z2752 117),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R u78 Z682 78),(R Z7072 u94 94),(R u78 Z682 78),(R u78 Z682 78)⟩,(R u68 Z1857 68),(R u121 Z2937 121),Z5084⟩,⟨⟨Z1018,(R Z7440 u46 46),Z1018,Z1018⟩,(R u48 Z2047 48),(R (R (R Z3315 u96 96) u112 112) u124 124),Z5541⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6370,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1373,Z7699,Z1373,Z1373⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z3741⟩,⟨⟨(R u65 Z427 65),Z6716,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u32 Z1608 32),(R u117 Z2789 117),(R (R (R (R Z4936 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z7136 u64 64) u94 94),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u117 Z1907 117),(R u121 Z3036 121),(R (R Z5196 u23 23) u87 87)⟩,⟨⟨Z1101,(R Z7463 u44 44),Z1101,Z1101⟩,(R u57 (R u42 Z2093 42) 57),Z3376,Z5834⟩⟩,⟨⟨⟨Z228,Z6450,Z228,Z228⟩,⟨(R u60 Z1398 60),(R Z7731 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u60 (R u50 Z2668 50) 60),Z3828⟩,⟨⟨(R u107 Z535 107),(R Z6873 u64 64),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1698 65),(R Z2880 u64 64),(R (R Z4964 u15 15) u79 79)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z7279 u46 46),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,Z1966,(R u121 (R u117 Z3142 117) 121),(R (R Z5303 u23 23) u87 87)⟩,⟨⟨(R u32 Z1200 32),(R Z7511 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u107 Z2224 107),Z3427,(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),(R Z6531 u64 64),(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1470,(R (R Z7764 u46 46) u94 94),Z1470,Z1470⟩,(R u53 Z2725 53),Z3868⟩,⟨⟨(R u68 Z589 68),(R (R Z7000 u64 64) u94 94),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u107 Z1802 107),Z2906,(R (R Z5032 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),Z7412,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2008,(R Z3232 u64 64),Z5368⟩,⟨⟨(R u121 Z1265 121),(R Z7639 u46 46),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2316 u46 46),Z3534,(R Z6154 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1337 u94 94),(R Z7682 u46 46),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u48 Z2403 48),Z3677⟩,⟨⟨(R u68 Z378 68),(R Z6654 u44 44),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1525 u14 14),(R Z7838 u46 46),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u53 Z2757 53),(R (R Z4917 u15 15) u79 79)⟩,⟨⟨(R u78 Z691 78),Z7083,(R u78 Z691 78),(R u78 Z691 78)⟩,(R u68 Z1863 68),(R u121 Z2942 121),Z5127⟩,⟨⟨(R u117 Z1056 117),(R Z7444 u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2059,Z3337,Z5686⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6390,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1379,(R Z7714 u46 46),Z1379,Z1379⟩,(R u50 Z2576 50),Z3761⟩,⟨⟨Z436,Z6785,Z436,Z436⟩,(R u32 Z1614 32),(R u53 Z2809 53),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨(R u65 Z845 65),(R (R Z7166 u44 44) u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1914 117),(R u121 Z3040 121),(R (R Z5223 u23 23) u87 87)⟩,⟨⟨Z1114,Z7476,Z1114,Z1114⟩,(R u121 Z2126 121),Z3384,Z5871⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z6478 u46 46),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z7740 u64 64) u94 94),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u60 (R u50 Z2680 50) 60),Z3833⟩,⟨⟨(R u4 Z551 4),(R Z6882 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1712,(R Z2885 u64 64),(R (R Z4975 u15 15) u79 79)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z7291 u64 64),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,Z1973,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z5312 u23 23) u87 87)⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R Z7525 u94 94),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u107 Z2232 107),Z3445,Z6070⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z6550 u44 44) u94 94),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1485,Z7779,Z1485,Z1485⟩,(R u53 (R Z2736 u49 49) 53),Z3876⟩,⟨⟨Z599,(R Z7022 u44 44),Z599,Z599⟩,(R Z1814 u67 67),Z2910,(R (R Z5049 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z7423,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2014,Z3237,Z5396⟩,⟨⟨(R u121 Z1274 121),(R Z7646 u94 94),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2322,Z3574,Z6202⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z6334 u46 46),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1341,(R Z7688 u94 94),Z1341,Z1341⟩,(R u107 Z2438 107),Z3708⟩,⟨⟨(R u1 Z392 1),(R Z6678 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1560 32),(R (R Z7844 u44 44) u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2761 53),(R (R (R (R Z4922 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u78 Z700 78),(R Z7108 u94 94),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u53 Z1874 53),(R u121 Z2979 121),Z5140⟩,⟨⟨(R u117 Z1069 117),(R Z7450 u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2072,Z3352,Z5707⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6406,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1388,Z7720,Z1388,Z1388⟩,Z2613,Z3778⟩,⟨⟨(R u78 Z472 78),Z6791,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u32 Z1623 32),(R u117 Z2833 117),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R Z885 u2 2),(R Z7197 u44 44),(R Z885 u2 2),(R Z885 u2 2)⟩,Z1937,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z5247 u23 23) u87 87)⟩,⟨⟨(R Z1124 u94 94),(R Z7480 u44 44),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),Z3412,Z5974⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z6494 u94 94),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1423,(R (R Z7754 u44 44) u94 94),Z1423,Z1423⟩,(R (R Z2713 u114 114) u124 124),Z3858⟩,⟨⟨(R u4 Z563 4),(R Z6945 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R Z1760 u66 66) u106 106),Z2895,(R (R Z4994 u15 15) u79 79)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z7365 u44 44),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z1977,Z3196,Z5323⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R Z7577 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u107 Z2237 107),Z3491,Z6114⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z6568 u64 64) u94 94),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1497 u94 94),(R (R Z7787 u44 44) u46 46),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u117 Z2741 117),Z3880⟩,⟨⟨(R u78 Z632 78),(R (R Z7033 u46 46) u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1828 4),(R u57 Z2928 57),(R (R Z5061 u23 23) u87 87)⟩,⟨⟨(R u68 Z1004 68),(R Z7429 u44 44),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2027,Z3257,Z5463⟩,⟨⟨(R u121 Z1280 121),(R (R Z7651 u64 64) u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3594,Z6234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6286,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1305,(R Z7672 u64 64),Z1305,Z1305⟩,Z2347,Z3615⟩,⟨⟨(R u68 Z365 68),(R Z6610 u44 44),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1505,Z7801,Z1505,Z1505⟩,(R u117 Z2748 117),Z3885⟩,⟨⟨(R Z651 u79 79),(R Z7048 u44 44),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1851 68),(R u121 Z2933 121),Z5077⟩,⟨⟨(R u68 Z1013 68),Z7435,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2033,Z3292,Z5528⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6354,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1368,(R Z7694 u94 94),Z1368,Z1368⟩,(R u48 Z2463 48),Z3737⟩,⟨⟨(R u65 Z421 65),Z6702,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),(R u117 Z2783 117),(R (R (R (R Z4932 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨Z758,(R Z7127 u64 64),Z758,Z758⟩,(R u117 Z1900 117),(R u60 (R u57 Z3003 57) 60),Z5168⟩,⟨⟨Z1093,(R Z7457 u46 46),Z1093,Z1093⟩,(R Z2082 u112 112),Z3372,Z5752⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z6434 u46 46),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1393,(R Z7727 u46 46),Z1393,Z1393⟩,Z2665,Z3806⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R (R Z6847 u64 64) u94 94),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,(R u65 Z1689 65),(R u117 Z2846 117),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨(R Z911 u66 66),(R (R Z7256 u64 64) u94 94),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1955,(R u57 (R u53 Z3122 53) 57),(R (R Z5287 u23 23) u87 87)⟩,⟨⟨Z1182,(R Z7488 u64 64),Z1182,Z1182⟩,(R u107 Z2221 107),Z3422,Z5998⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),(R Z6518 u46 46),(R (R (R Z306 u3 3) u15 15) u23 23),(R (R (R Z306 u3 3) u15 15) u23 23)⟩,⟨Z1447,(R (R Z7760 u44 44) u94 94),Z1447,Z1447⟩,(R (R Z2718 u114 114) u124 124),Z3863⟩,⟨⟨(R u68 Z583 68),(R Z6988 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1789 u3 3) u43 43),Z2903,(R (R Z5008 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z7405,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2004,(R Z3209 u94 94),Z5355⟩,⟨⟨(R u57 Z1248 57),Z7634,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3505,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,(R (R Z7678 u44 44) u46 46),Z1330,Z1330⟩,(R u78 Z2394 78),Z3647⟩,⟨⟨(R u68 Z372 68),(R Z6626 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1513 32),(R (R Z7829 u46 46) u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 (R u50 Z2754 50) 53),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u78 Z683 78),Z7076,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u68 Z1859 68),(R u121 Z2938 121),Z5086⟩,⟨⟨Z1023,Z7441,Z1023,Z1023⟩,(R u48 Z2050 48),(R (R (R Z3316 u96 96) u112 112) u124 124),Z5565⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6378,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1374,(R Z7700 u44 44),Z1374,Z1374⟩,(R u121 (R u117 Z2544 117) 121),Z3756⟩,⟨⟨(R u65 Z428 65),Z6725,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 Z1609 32),Z2806,(R (R Z4937 u15 15) u79 79)⟩,⟨⟨(R u1 Z814 1),(R Z7159 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1909 117),(R u121 (R u107 Z3037 107) 121),(R (R Z5197 u23 23) u87 87)⟩,⟨⟨Z1103,(R Z7464 u46 46),Z1103,Z1103⟩,(R u121 (R u107 Z2121 107) 121),Z3378,Z5837⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z6454 u94 94),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z7735 u94 94),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u60 Z2671 60),Z3829⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z6875 u44 44),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R u65 Z1700 65),(R Z2881 u64 64),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z7282 u64 64),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,Z1968,(R u121 (R u117 Z3148 117) 121),(R (R Z5305 u23 23) u87 87)⟩,⟨⟨(R u32 Z1202 32),Z7516,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u107 Z2226 107),Z3430,Z6022⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),(R Z6534 u94 94),(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,⟨Z1471,(R (R (R Z7765 u46 46) u64 64) u94 94),Z1471,Z1471⟩,(R u53 Z2728 53),Z3873⟩,⟨⟨(R u68 Z590 68),(R Z7004 u44 44),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1803,Z2907,(R (R Z5034 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),Z7417,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2010,(R Z3233 u64 64),Z5369⟩,⟨⟨(R u121 Z1268 121),Z7640,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2318 u46 46),Z3563,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1338,(R (R Z7684 u46 46) u64 64),Z1338,Z1338⟩,(R u48 Z2404 48),Z3690⟩,⟨⟨(R u68 Z379 68),(R Z6658 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1553,(R (R Z7839 u46 46) u64 64),Z1553,Z1553⟩,(R u53 (R u50 Z2758 50) 53),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨(R u78 Z693 78),Z7089,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u68 Z1864 68),(R u121 Z2943 121),Z5130⟩,⟨⟨(R u117 Z1058 117),(R Z7447 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2062,Z3339,Z5698⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6394,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1381,(R Z7717 u64 64),Z1381,Z1381⟩,(R (R u50 (R Z2581 u49 49) 50) u58 58),Z3762⟩,⟨⟨Z440,Z6786,Z440,Z440⟩,(R u32 Z1617 32),(R u53 Z2817 53),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z859,(R (R Z7169 u46 46) u64 64),Z859,Z859⟩,(R u117 Z1917 117),(R u121 (R u107 Z3041 107) 121),(R (R Z5227 u23 23) u87 87)⟩,⟨⟨Z1118,Z7477,Z1118,Z1118⟩,(R u121 Z2128 121),Z3385,Z5958⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6486,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z7744 u46 46) u94 94),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u60 (R u50 Z2681 50) 60),Z3835⟩,⟨⟨(R u4 Z554 4),(R Z6883 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u42 Z1723 42),Z2892,(R (R Z4977 u15 15) u79 79)⟩,⟨⟨Z947,Z7301,Z947,Z947⟩,Z1974,(R (R Z3180 u58 58) u64 64),Z5316⟩,⟨⟨(R (R Z1230 u87 87) u96 96),(R (R Z7527 u46 46) u94 94),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u107 Z2233 107),Z3446,(R Z6082 u44 44)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6558 u94 94),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,(R Z7782 u44 44),Z1487,Z1487⟩,(R u117 Z2737 117),Z3877⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z7026 u64 64),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z1818,Z2911,(R (R Z5050 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),(R Z7424 u94 94),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2024,Z3243,Z5408⟩,⟨⟨(R u121 Z1276 121),(R (R Z7647 u44 44) u94 94),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2323,Z3589,(R Z6218 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z6338,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1349,(R Z7689 u94 94),Z1349,Z1349⟩,(R u107 Z2439 107),Z3710⟩,⟨⟨(R u1 Z395 1),(R Z6682 u44 44),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1566,(R (R (R Z7845 u44 44) u46 46) u64 64),Z1566,Z1566⟩,(R u53 Z2762 53),(R (R (R (R Z4923 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z7117 u64 64),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R u53 Z1879 53),(R (R (R Z2998 u106 106) u114 114) u124 124),Z5143⟩,⟨⟨Z1076,(R Z7451 u94 94),Z1076,Z1076⟩,(R Z2077 u112 112),Z3353,Z5730⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6410 u94 94),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1389,(R Z7722 u64 64),Z1389,Z1389⟩,Z2623,Z3780⟩,⟨⟨(R u78 Z478 78),(R Z6792 u64 64),(R u78 Z478 78),(R u78 Z478 78)⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2834 117),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨Z891,(R Z7237 u64 64),Z891,Z891⟩,(R Z1945 u46 46),(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),(R (R Z5254 u23 23) u87 87)⟩,⟨⟨Z1125,(R (R Z7482 u44 44) u64 64),Z1125,Z1125⟩,(R u107 Z2216 107),Z3413,Z5978⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6498,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z7755 u46 46) u94 94),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R (R Z2714 u114 114) u124 124),Z3859⟩,⟨⟨(R u68 Z574 68),(R Z6970 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),Z2897,(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z7387 u64 64),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z1982,Z3198,Z5326⟩,⟨⟨(R Z1234 u96 96),Z7585,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u107 Z2238 107),Z3495,Z6118⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6570,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1498 u94 94),(R Z7788 u44 44),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 Z2742 117),Z3881⟩,⟨⟨(R u78 Z633 78),(R Z7035 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u4 Z1831 4),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z5062 u23 23) u87 87)⟩,⟨⟨(R u68 Z1006 68),(R Z7430 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2028,Z3258,Z5499⟩,⟨⟨Z1288,(R Z7655 u44 44),Z1288,Z1288⟩,Z2342,Z3596,Z6250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6294,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1310 u58 58),(R Z7673 u44 44),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2382,Z3619⟩,⟨⟨(R u68 Z366 68),(R Z6614 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1507,(R (R Z7811 u44 44) u64 64),Z1507,Z1507⟩,(R u117 Z2750 117),(R (R (R (R Z4904 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u78 Z679 78),Z7068,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u68 Z1853 68),(R u121 Z2934 121),Z5080⟩,⟨⟨(R u68 Z1015 68),Z7438,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u48 Z2038 48),(R (R Z3311 u112 112) u124 124),Z5531⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6358,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1370,(R Z7695 u94 94),Z1370,Z1370⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3738⟩,⟨⟨(R u65 Z422 65),(R Z6706 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1604 u79 79) u87 87) u96 96),(R u117 Z2787 117),(R (R (R (R Z4933 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z7131 u94 94),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,(R u117 Z1903 117),(R u57 Z3010 57),Z5171⟩,⟨⟨Z1098,Z7458,Z1098,Z1098⟩,Z2083,Z3373,Z5831⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6442,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,(R Z7728 u46 46),Z1394,Z1394⟩,Z2666,Z3823⟩,⟨⟨Z522,(R Z6862 u64 64),Z522,Z522⟩,(R u65 Z1692 65),Z2859,(R (R Z4961 u15 15) u79 79)⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z7260 u44 44),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,Z1961,(R u57 (R u53 Z3123 53) 57),(R (R Z5290 u23 23) u87 87)⟩,⟨⟨(R u32 Z1196 32),Z7501,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u107 Z2222 107),Z3424,Z6006⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),Z6526,(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨Z1450,(R (R (R Z7762 u44 44) u64 64) u94 94),Z1450,Z1450⟩,(R u53 Z2721 53),Z3864⟩,⟨⟨(R u68 Z586 68),(R Z6991 u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u107 Z1796 107),Z2904,(R (R Z5010 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R Z7406 u44 44),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2005,Z3211,Z5362⟩,⟨⟨(R u57 Z1253 57),Z7637,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2295,Z3528,Z6146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6310 u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1335 u94 94),(R Z7679 u44 44),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R (R Z2395 u106 106) u112 112),Z3651⟩,⟨⟨(R u68 Z373 68),(R Z6638 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1515 32),(R (R Z7833 u44 44) u46 46),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2755 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R u78 Z685 78),(R Z7077 u44 44),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u68 Z1860 68),(R u121 Z2939 121),Z5087⟩,⟨⟨(R u53 Z1032 53),Z7442,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2053,Z3317,Z5586⟩⟩,⟨⟨⟨Z175,(R Z6382 u44 44),Z175,Z175⟩,⟨Z1375,(R Z7701 u46 46),Z1375,Z1375⟩,(R u121 (R u117 Z2550 117) 121),Z3758⟩,⟨⟨(R u65 Z430 65),(R Z6730 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u32 Z1611 32),(R u53 Z2807 53),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),(R Z7162 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1911 117),(R u121 Z3038 121),(R (R Z5200 u23 23) u87 87)⟩,⟨⟨Z1105,Z7466,Z1105,Z1105⟩,(R u121 (R u107 Z2123 107) 121),Z3380,Z5864⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6458,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u32 Z1405 32),(R (R Z7736 u44 44) u94 94),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2673,Z3830⟩,⟨⟨Z546,(R (R Z6877 u44 44) u64 64),Z546,Z546⟩,(R u65 Z1703 65),(R Z2883 u64 64),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨Z917,(R (R Z7286 u44 44) u64 64),Z917,Z917⟩,Z1971,(R u121 (R u117 Z3149 117) 121),(R (R Z5306 u23 23) u87 87)⟩,⟨⟨Z1221,(R Z7518 u46 46),Z1221,Z1221⟩,(R u107 Z2228 107),Z3441,(R Z6026 u64 64)⟩⟩,⟨⟨⟨Z334,(R Z6538 u94 94),Z334,Z334⟩,⟨Z1472,(R (R Z7767 u64 64) u94 94),Z1472,Z1472⟩,(R u53 Z2729 53),Z3874⟩,⟨⟨(R u68 Z592 68),Z7006,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u107 Z1805 107),Z2908,(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),Z7421,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2012,(R Z3234 u64 64),Z5372⟩,⟨⟨(R u121 Z1270 121),Z7641,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2319 u46 46),Z3566,(R Z6166 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6326,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1339 u94 94),(R Z7686 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u48 Z2409 48),Z3692⟩,⟨⟨Z387,Z6666,Z387,Z387⟩,⟨(R u32 Z1554 32),(R Z7841 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 (R u50 Z2759 50) 53),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨(R u78 Z696 78),Z7092,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1865,(R u121 Z2944 121),Z5134⟩,⟨⟨(R u117 Z1059 117),(R (R Z7448 u44 44) u94 94),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2066,Z3341,Z5701⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6398 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1384,(R Z7718 u44 44),Z1384,Z1384⟩,(R (R u50 (R Z2582 u49 49) 50) u58 58),Z3763⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6787,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,(R u32 Z1618 32),(R u53 Z2818 53),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨Z864,(R Z7171 u64 64),Z864,Z864⟩,Z1919,(R u60 Z3061 60),(R (R Z5230 u23 23) u87 87)⟩,⟨⟨Z1121,(R Z7478 u64 64),Z1121,Z1121⟩,(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),Z3386,Z5962⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z6490 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z7747 u64 64) u94 94),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,Z2698,Z3837⟩,⟨⟨(R u4 Z557 4),Z6940,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u50 (R u42 Z1726 42) 50),Z2893,(R (R Z4978 u15 15) u79 79)⟩,⟨⟨Z952,(R Z7342 u64 64),Z952,Z952⟩,Z1975,(R (R (R Z3181 u46 46) u58 58) u64 64),Z5319⟩,⟨⟨(R Z1231 u87 87),(R Z7528 u94 94),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u107 Z2235 107),Z3488,Z6102⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6562 u94 94),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1495 u94 94),(R Z7783 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 Z2738 117),Z3878⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z7028 u44 44),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u4 Z1822 4),(R u57 Z2921 57),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),Z7425,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2025,Z3247,Z5414⟩,⟨⟨(R u121 Z1277 121),(R Z7649 u94 94),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2325,Z3591,Z6226⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6342,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1361,(R Z7691 u94 94),Z1361,Z1361⟩,Z2441,Z3713⟩,⟨⟨(R u1 Z398 1),(R (R Z6686 u44 44) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1592,(R (R Z7847 u44 44) u64 64),Z1592,Z1592⟩,(R u53 Z2763 53),(R (R (R (R Z4925 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z7122,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u53 Z1883 53),Z2999,Z5144⟩,⟨⟨Z1087,(R (R Z7452 u64 64) u94 94),Z1087,Z1087⟩,(R Z2078 u112 112),Z3355,Z5745⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6418,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1390,(R (R Z7723 u44 44) u46 46),Z1390,Z1390⟩,Z2649,Z3782⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z6817 u64 64),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R (R u32 Z1629 32) u64 64),(R u117 Z2835 117),(R (R Z4952 u15 15) u79 79)⟩,⟨⟨Z892,(R Z7244 u46 46),Z892,Z892⟩,(R Z1948 u46 46),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),(R (R Z5257 u23 23) u87 87)⟩,⟨⟨(R Z1126 u94 94),(R Z7484 u46 46),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2217 107),Z3415,Z5986⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6502,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7756 u94 94),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R Z2715 u114 114),Z3860⟩,⟨⟨(R u68 Z577 68),(R Z6981 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),Z2899,(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R Z967 u67 67),(R (R Z7391 u44 44) u64 64),(R Z967 u67 67),(R Z967 u67 67)⟩,Z1984,(R Z3206 u94 94),Z5338⟩,⟨⟨Z1235,(R Z7611 u64 64),Z1235,Z1235⟩,(R u107 Z2239 107),Z3498,Z6126⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6594,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1501 32),(R (R Z7790 u44 44) u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2744 117),Z3882⟩,⟨⟨(R u78 Z634 78),(R Z7036 u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u4 Z1834 4),(R u121 Z2930 121),(R (R Z5072 u23 23) u87 87)⟩,⟨⟨(R u68 Z1008 68),Z7431,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2029,Z3259,Z5502⟩,⟨⟨Z1299,(R Z7656 u46 46),Z1299,Z1299⟩,Z2344,Z3601,(R Z6254 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1317,(R Z7674 u46 46),Z1317,Z1317⟩,(R u78 Z2383 78),Z3620⟩,⟨⟨(R u68 Z367 68),Z6618,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1509,(R (R Z7814 u46 46) u64 64),Z1509,Z1509⟩,(R u117 Z2751 117),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R u78 Z680 78),Z7071,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u68 Z1854 68),(R u121 Z2936 121),Z5083⟩,⟨⟨(R u68 Z1016 68),(R Z7439 u44 44),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u48 Z2044 48),(R (R (R Z3313 u96 96) u112 112) u124 124),Z5534⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6362 u94 94),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1372,(R (R Z7696 u64 64) u94 94),Z1372,Z1372⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z3739⟩,⟨⟨(R u65 Z424 65),(R Z6710 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1607 32),(R u117 Z2788 117),(R (R (R (R Z4935 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z7134 u94 94),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,(R u117 Z1905 117),(R u57 Z3012 57),Z5192⟩,⟨⟨Z1100,Z7462,Z1100,Z1100⟩,(R u57 (R u42 Z2089 42) 57),Z3375,Z5833⟩⟩,⟨⟨⟨Z225,(R Z6446 u64 64),Z225,Z225⟩,⟨(R u32 Z1395 32),(R (R Z7729 u46 46) u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u50 Z2667 50),Z3827⟩,⟨⟨(R u107 Z529 107),(R Z6869 u44 44),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u65 Z1694 65),Z2878,(R (R Z4962 u15 15) u79 79)⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z7271 u64 64),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,Z1965,(R u121 (R u117 Z3136 117) 121),(R (R Z5291 u23 23) u87 87)⟩,⟨⟨(R u32 Z1197 32),(R Z7502 u94 94),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u107 Z2223 107),Z3425,(R Z6010 u44 44)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R Z6530 u64 64),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1469,(R (R Z7763 u46 46) u94 94),Z1469,Z1469⟩,(R u53 Z2724 53),Z3866⟩,⟨⟨(R u68 Z587 68),(R Z6995 u94 94),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u107 Z1799 107),Z2905,(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),(R Z7407 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2007,Z3231,Z5365⟩,⟨⟨(R u57 Z1254 57),(R Z7638 u44 44),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2308,Z3531,(R Z6150 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1336 u94 94),(R (R Z7681 u44 44) u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2401,Z3675⟩,⟨⟨(R u68 Z377 68),(R Z6650 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1518,(R (R Z7836 u44 44) u64 64),Z1518,Z1518⟩,(R u53 Z2756 53),(R (R Z4916 u15 15) u79 79)⟩,⟨⟨(R u78 Z687 78),(R Z7081 u64 64),(R u78 Z687 78),(R u78 Z687 78)⟩,(R u68 Z1862 68),(R u121 Z2940 121),Z5113⟩,⟨⟨(R u53 Z1043 53),(R Z7443 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2057,Z3331,Z5658⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6386 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1377,(R Z7704 u64 64),Z1377,Z1377⟩,(R u121 (R u117 Z2551 117) 121),Z3759⟩,⟨⟨(R u65 Z431 65),Z6780,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 Z1612 32),(R u53 Z2808 53),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u65 Z843 65),(R Z7164 u44 44),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1913 117),(R u121 (R u107 Z3039 107) 121),(R (R Z5207 u23 23) u87 87)⟩,⟨⟨Z1108,(R Z7467 u64 64),Z1108,Z1108⟩,(R u121 (R u107 Z2125 107) 121),Z3382,Z5865⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6462,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u32 Z1406 32),(R Z7738 u94 94),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u60 (R u50 Z2677 50) 60),Z3832⟩,⟨⟨(R u4 Z548 4),(R (R Z6880 u46 46) u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1706,(R Z2884 u64 64),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z7289 u46 46) u64 64),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,Z1972,Z3158,(R (R Z5309 u23 23) u87 87)⟩,⟨⟨Z1224,Z7519,Z1224,Z1224⟩,(R u107 Z2230 107),Z3443,Z6042⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6546 u94 94),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R (R Z7768 u64 64) u94 94),Z1473,Z1473⟩,(R u53 Z2735 53),Z3875⟩,⟨⟨Z595,(R Z7015 u64 64),Z595,Z595⟩,(R u107 Z1808 107),Z2909,(R (R Z5047 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),(R Z7422 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2013,(R Z3235 u64 64),Z5393⟩,⟨⟨(R u121 Z1271 121),(R Z7642 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2320 u46 46),Z3572,Z6174⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R Z6330 u44 44),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1340 u94 94),(R Z7687 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2415,Z3707⟩,⟨⟨(R u1 Z389 1),(R (R Z6674 u44 44) u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1557 32),(R (R Z7843 u44 44) u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 (R u50 Z2760 50) 53),(R (R (R (R Z4921 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z7107,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1871,(R u121 Z2945 121),Z5137⟩,⟨⟨(R u117 Z1067 117),(R (R Z7449 u46 46) u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2068,Z3351,Z5704⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6402,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1386,(R Z7719 u46 46),Z1386,Z1386⟩,(R (R u50 (R Z2585 u49 49) 50) u58 58),Z3776⟩,⟨⟨(R u78 Z467 78),(R Z6788 u44 44),(R u78 Z467 78),(R u78 Z467 78)⟩,(R u32 Z1620 32),(R u53 Z2820 53),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨(R u50 Z882 50),Z7191,(R u50 Z882 50),(R u50 Z882 50)⟩,Z1924,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),(R (R Z5231 u23 23) u87 87)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7479 u44 44) u46 46),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),Z3390,Z5970⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z6492 u64 64),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1422,(R (R Z7753 u64 64) u94 94),Z1422,Z1422⟩,Z2699,Z3854⟩,⟨⟨(R u4 Z560 4),(R Z6941 u44 44),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u50 (R u42 Z1729 42) 50),Z2894,(R (R Z4991 u15 15) u79 79)⟩,⟨⟨Z958,(R (R Z7361 u64 64) u94 94),Z958,Z958⟩,Z1976,(R (R Z3183 u46 46) u58 58),Z5322⟩,⟨⟨(R (R Z1232 u87 87) u96 96),(R Z7562 u46 46),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u107 Z2236 107),Z3489,Z6110⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6566 u64 64) u94 94),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1496 u94 94),Z7784,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u117 Z2740 117),Z3879⟩,⟨⟨(R u78 Z631 78),(R (R Z7030 u44 44) u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1825 4),(R u57 Z2922 57),(R (R Z5056 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z7428,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2026,Z3256,Z5417⟩,⟨⟨(R u121 Z1279 121),(R Z7650 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2330,Z3593,(R Z6230 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R Z6346 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1363,(R (R Z7692 u44 44) u94 94),Z1363,Z1363⟩,(R u107 Z2444 107),Z3733⟩,⟨⟨(R u65 Z415 65),(R Z6690 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z7850 u46 46) u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u117 Z2781 117),(R (R (R (R Z4926 u15 15) u23 23) u79 79) u87 87)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z7123 u44 44),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u53 Z1885 53),(R u60 (R u57 Z3000 57) 60),Z5146⟩,⟨⟨Z1088,Z7455,Z1088,Z1088⟩,(R Z2080 u112 112),Z3357,Z5748⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6426,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1391,(R Z7724 u44 44),Z1391,Z1391⟩,Z2660,Z3801⟩,⟨⟨Z493,(R Z6828 u64 64),Z493,Z493⟩,(R (R u32 Z1630 32) u64 64),(R u117 Z2843 117),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨Z895,Z7245,Z895,Z895⟩,Z1952,(R u57 (R u53 Z3110 53) 57),(R (R Z5260 u23 23) u87 87)⟩,⟨⟨(R Z1127 u94 94),(R (R Z7485 u46 46) u64 64),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2219 107),Z3417,(R Z5990 u94 94)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),Z6506,(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7758 u64 64) u94 94),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R (R Z2716 u114 114) u124 124),Z3861⟩,⟨⟨(R u68 Z580 68),(R Z6982 u94 94),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R (R Z1764 u66 66) u106 106) u114 114),Z2901,(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z7400,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,Z1986,(R Z3207 u94 94),Z5339⟩,⟨⟨(R u57 Z1239 57),(R Z7622 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2240 107),Z3500,(R Z6130 u94 94)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6602,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1502 32),(R Z7791 u46 46),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u117 Z2745 117),Z3883⟩,⟨⟨(R u78 Z635 78),Z7038,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u4 Z1837 4),(R u121 Z2931 121),Z5074⟩,⟨⟨(R u68 Z1010 68),(R Z7433 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2030,Z3260,Z5521⟩,⟨⟨Z1300,(R Z7659 u64 64),Z1300,Z1300⟩,Z2345,Z3603,Z6262⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18441 ok18441)
