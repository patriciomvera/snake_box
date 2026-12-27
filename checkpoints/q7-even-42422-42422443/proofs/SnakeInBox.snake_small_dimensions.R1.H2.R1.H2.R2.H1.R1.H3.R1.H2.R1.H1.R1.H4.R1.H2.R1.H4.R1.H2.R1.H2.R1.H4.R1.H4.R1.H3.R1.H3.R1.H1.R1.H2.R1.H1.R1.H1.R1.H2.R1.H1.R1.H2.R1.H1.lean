import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506479) (lf 14899331086) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1080976069681348684) (lf 14765555780) (lf 88859811084653856798556166)) (node (lf 614411) (lf 95664223191086) (lf 614411) (lf 614411)) (node (lf 66528037642313) (lf 15234859020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3440987) (lf 999889287296352278) (lf 1812045835)) (node (lf 97318524510375) (lf 112155286667292) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412361) (lf 9371981916323250487348) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 124805576097828) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 8925839388) (lf 855771894291857440) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1117005965339246620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 138553901154406) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 1044959922616074328) (lf 8121131109) (lf 8121131109))) (node (node (lf 12483518602) (lf 918833288956182580) (lf 122057602334768) (lf 12483518602)) (node (lf 4765294659) (lf 927843783054671916) (lf 4765294659) (lf 4765294659)) (node (lf 139653010940118) (lf 117654455763028) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 990896381021896716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3473723) (lf 999887088138846228) (lf 1597575)) (node (lf 3825541157) (lf 126452763508820) (lf 1044956074325377112) (lf 3825541157)) (node (lf 121510062301387) (lf 9372080992216517935150) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 1022399588717477908) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3408231) (lf 999913476552523798) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 1135002771930857500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 139650460008506) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856716849) (lf 1044959919260631078) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 9060515868) (lf 14765260832) (lf 99516071190675)) (node (lf 1531963) (lf 1080987063388209180) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9150512904345811009594) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 6051198665889813790732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478020865789331144716) (lf 12482723845) (lf 127555160834096) (lf 10478020865789331144716)) (node (lf 109964384813188) (lf 1144027563506122796) (lf 109964384813188) (lf 109964384813188)) (node (lf 123709890961617) (lf 1135043453861691476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 81373390077966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3375437) (lf 882786895388966932) (lf 122887)) (node (lf 3154485291) (lf 1080987064797626464) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 8264979113515059462196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 1022401787874983958) (lf 1958115) (lf 1958115))) (node (node (lf 783705509597364358) (lf 3457393) (lf 90170288537626) (lf 783705509597364358)) (node (lf 1466419) (lf 688156) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 131955220676686) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 1044959920468590648) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 1089580) (lf 1044925280483246116) (lf 1253401)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297449857048) (lf 9298239979323086733370) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164280) (lf 6789095450437302304780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830169) (lf 15436128358) (lf 122058541875260) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 1144050653250650156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 1135033558256894052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 999887087736193038) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3473749) (lf 114359142055956) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1144040757645852677) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606508239) (lf 1080962874132299828) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 1022435873004388378) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 3219847) (lf 999913476820959258) (lf 9731956877)) (node (lf 33538661834773) (lf 1116994970222805020) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308436063486623764) (lf 136353804124246) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 16845930564) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 11677319173) (lf 855775192826740774) (lf 12416393365)) (node (lf 12819325103) (lf 1080962874132037676) (lf 12819325103) (lf 12819325103)) (node (lf 23220273178) (lf 9298194953222417596492) (lf 23220273178) (lf 23220273178)) (node (lf 2072827) (lf 999889286625263628) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 17046757502) (lf 990900782423916606) (lf 12013854883)) (node (lf 13490512069) (lf 126455514972206) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 1022398488668962828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178789) (lf 120955809005582) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3277107) (lf 6789095454835348815892) (lf 286731)) (node (lf 127005338427555) (lf 1144026464598868044) (lf 8560226107782356140102) (lf 127005338427555)) (node (lf 13893198019) (lf 8265105211006091182126) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404873) (lf 1022401787338113038) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3318163) (lf 96767089967126) (lf 9597722763)) (node (lf 97318524477583) (lf 123151745122332) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 9372062981116543303732) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 1022431475628900388) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 98964972404764) (lf 10737909792) (lf 10403111059)) (node (lf 1515577) (lf 123151745450012) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 139654083887216) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 1859804) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236557) (lf 98964972798004) (lf 104465416306736) (lf 18143888236557)) (node (lf 13624729795) (lf 102261292744748) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1080987063388209236) (lf 1843297) (lf 1843297)) (node (lf 210015244632126) (lf 107761535320076) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335443) (lf 3309885) (lf 7969732111551181389844) (lf 1335443)) (node (lf 7046897705) (lf 136348368306260) (lf 127558248792168) (lf 7046897705)) (node (lf 121509793849485) (lf 12080283700) (lf 121509793849485) (lf 121509793849485)) (node (lf 909411) (lf 1022413882368851988) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 3309929) (lf 14765178902) (lf 81000834017453136398098436)) (node (lf 62125695688745) (lf 927840484519739420) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 123158993305676) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 138000520937520) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 131950321729564) (lf 91270471270436) (lf 98966046916740)) (node (lf 11584834534455804051498) (lf 136347495727132) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287332425) (lf 1008908577555513402) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114800375) (lf 7010429357724455305228) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214780943) (lf 13691297868) (lf 104465953177656) (lf 2214780943)) (node (lf 56630151028807) (lf 136347495596076) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714764496) (lf 9298167937122211463254) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178761) (lf 7010438366023221690382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3359055) (lf 1044916484390223892) (lf 1171591)) (node (lf 12550791339) (lf 131950321729636) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 9297996781644673400884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 1022435872735952918) (lf 1859787) (lf 1859787))) (node (node (lf 927837190347636870) (lf 3391859) (lf 999900282681229338) (lf 927837190347636870)) (node (lf 3959840803) (lf 15435874332) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 14362001492) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 124807857881148) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 113258623778860) (lf 104464611000356) (lf 5972893719)) (node (lf 68723570860077) (lf 95663149137964) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043081) (lf 9372080998813587701818) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 990876589812301836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813457) (lf 16107044871) (lf 122058944577596) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 7527082325669036064814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1135043453861691492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 8560027918612425900046) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3408215) (lf 1044956069761974292) (lf 1253509)) (node (lf 1433647) (lf 1144046255673950320) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 9298122882434240004148) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315497005) (lf 10335576090) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 3441021) (lf 1044956070164627482) (lf 10805715085)) (node (lf 31339638464533) (lf 112155823800348) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 126458870415456) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 124809469542470) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 918829990421299246) (lf 104464745218086) (lf 14564139161)) (node (lf 139650796044462) (lf 13690830892) (lf 139650796044462) (lf 139650796044462)) (node (lf 138553499295948) (lf 963883575726997582) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 7674638245168773726220) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 88253503491431971867082756) (lf 102263507681338) (lf 1044956072580546622) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 139649654702126) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1022407284762116108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 999903580410855438) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 990876590349172756) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1135020364721520718) (lf 14899789894) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 1080959575597547566) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 936826794463068174) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403045515) (lf 3490145) (lf 10066821142) (lf 10403045515)) (node (lf 105015105904783) (lf 136347495268380) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 12482936890) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 11006664740) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 1105948) (lf 990899680899006496) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 136347495596060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191327264458147414166) (lf 7600977394952135344186) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 2056414) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 1080962875541815348) (lf 108863462883376) (lf 33537051025421)) (node (lf 55531042021443) (lf 927853678659469356) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556703776) (lf 136347495727188) (lf 193520556703776) (lf 193520556703776)) (node (lf 1148555360443678942) (lf 14765096972) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 106501) (lf 3195205) (lf 7674638249566820237332) (lf 106501)) (node (lf 15637749927) (lf 139647037456468) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 126455917625396) (lf 130306960662733) (lf 130306960662733)) (node (lf 811051) (lf 1130511268542185492) (lf 811051) (lf 811051))) (node (node (lf 112159850864772) (lf 3441003) (lf 720660606801412122) (lf 112159850864772)) (node (lf 11216124826914660876304) (lf 1035926877187244060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 136353133035596) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 11811971120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838659603) (lf 136348502523932) (lf 7010591500505180471332) (lf 5838659603)) (node (lf 11584834533905444192282) (lf 1135033558256893980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426865689) (lf 9150548933142830039098) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 999880490532110348) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228079639) (lf 688133) (lf 122060556140600) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 1135024762163740716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 9298239994716249522262) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 82472901722126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3490127) (lf 104463537258516) (lf 335889)) (node (lf 837765199679471754) (lf 138547391594596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364581849158054887438) (lf 8265060178308352278580) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 15234940950) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3252619) (lf 122056125939738) (lf 3288473615)) (node (lf 12148170915) (lf 17046683676) (lf 12148170915) (lf 12148170915)) (node (lf 679955) (lf 16107044948) (lf 679955) (lf 679955)) (node (lf 974931) (lf 127558583386172) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 8926298156) (lf 118758262374436) (lf 3825475609)) (node (lf 68723570810909) (lf 12080021548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117015867454570696) (lf 1117004865827668044) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 720652910220017676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2885984291) (lf 16643981319) (lf 13959299132) (lf 2885984291)) (node (lf 5973286983) (lf 9297969756748374245422) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 9372026979807314968678) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375389) (lf 91268994875406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384593) (lf 3178841) (lf 5903651740395191353366) (lf 1384593)) (node (lf 26941189316623) (lf 1144052852273938437) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1035926877187637300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 124805307662368) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 3359103) (lf 127553684439066) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 1080976068271767580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 139653010145376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 1022435876628267088) (lf 2056403) (lf 2056403))) (node (node (lf 237595) (lf 95666437914670) (lf 114360350015526) (lf 237595)) (node (lf 12416589985) (lf 15033172012) (lf 12416589985) (lf 12416589985)) (node (lf 16913244364) (lf 1135020364117213262) (lf 16913244364) (lf 16913244364)) (node (lf 1711436585663037500) (lf 828739301277106188) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 92370051022980) (lf 1135009369739460666) (lf 7674737355146901635140) (lf 92370051022980)) (node (lf 15638077641) (lf 9297996778346138517550) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1022421578413490188) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 8560172033800502018062) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 720657308266528788) (lf 1597573)) (node (lf 3288670247) (lf 123154228576340) (lf 14765654096) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 9150620984139798331438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992019110232232) (lf 138003608616974) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624369291) (lf 3424613) (lf 107762206408726) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 11677319196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 126456320278586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040714415) (lf 1022425978204897318) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801187861) (lf 8926167068) (lf 114359947362336) (lf 46732801187861)) (node (lf 136901614280873) (lf 1035945568885194780) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798001593970114710) (lf 9150503897146556252218) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105268) (lf 7674485122781442850828) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 33537050976269) (lf 1144013269854748677) (lf 118759067680816) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 1117004865827602476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 1135033558256894036) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 7674512145478718750734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3162439) (lf 828743699323617300) (lf 1155205)) (node (lf 12416589993) (lf 1080981567239487574) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 139650057355316) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 124809334915092) (lf 1941731) (lf 1941731))) (node (node (lf 5301985295) (lf 3285391) (lf 999887088541499418) (lf 5301985295)) (node (lf 132503030849681) (lf 1144013269854748700) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353681) (lf 117661569302606) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1022425979412856888) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963853893275631750) (lf 139647037456412) (lf 882795691481989156) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 1144046255204073500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103971162662587912732344344) (lf 1080966172667314234) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440295513) (lf 7010438364923710062604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1288063580436119566) (lf 15033491552) (lf 882809985133166652) (lf 1288063580436119566)) (node (lf 127008023060679) (lf 1117019159478976556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 1035951066443448416) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 999883789201260558) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3342673) (lf 107762072190996) (lf 598057)) (node (lf 33538393350181) (lf 1080990363332509798) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945547) (lf 9371873829932193398836) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 84669039607834) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 3449251) (lf 999903581216161818) (lf 5435957261)) (node (lf 1482805) (lf 963872580610506780) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 123159664394326) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1022431477776384068) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 138547525812268) (lf 127554355527716) (lf 10805780631)) (node (lf 4228341807) (lf 98961684070444) (lf 4228341807) (lf 4228341807)) (node (lf 9150593986187843141784) (lf 1117004865827799116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521802424) (lf 87970325725196) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208532131) (lf 16912449543) (lf 14899970108) (lf 11208532131)) (node (lf 7047028805) (lf 11677630510) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 9298276037806919712880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 96766553096206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646761) (lf 3293529) (lf 7010483406417541988374) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 95660598984732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 1144013269855141940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 15235022880) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 3473791) (lf 91270202834976) (lf 1543675923)) (node (lf 101716973625493) (lf 113255335444508) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 16912449636) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 15235416144) (lf 1728691) (lf 1728691))) (node (node (lf 483355) (lf 1135002772535476270) (lf 127554489745446) (lf 483355)) (node (lf 12752126112) (lf 16643981356) (lf 12752126112) (lf 12752126112)) (node (lf 140202833862863) (lf 1135020364117344334) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105000128748) (lf 882782497342455820) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1368103) (lf 112159112200268) (lf 8560226106682844512324) (lf 1368103)) (node (lf 5167996995) (lf 927837186387722286) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642341) (lf 1022435872064864268) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 999917874062229518) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 127552879132686) (lf 90119)) (node (lf 10847144904496058220550) (lf 1117004866700378188) (lf 14899773508) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1080959575597416494) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 16845471756) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 3473755) (lf 90170020102166) (lf 2885787659)) (node (lf 105015240155307) (lf 113254932512796) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 9150666023434607001652) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 137999715631140) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 2953019399) (lf 882793492458733600) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1135020364117164060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 139653412798566) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 15235481688) (lf 8121131093) (lf 8121131093))) (node (node (lf 102264984453258) (lf 98964972666932) (lf 1044931877553012784) (lf 102264984453258)) (node (lf 13356277955) (lf 102260219002924) (lf 13356277955) (lf 13356277955)) (node (lf 139653010940110) (lf 1117010363385823316) (lf 139653010940110) (lf 139653010940110)) (node (lf 210015244697710) (lf 999903580276637708) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1204363) (lf 3506491) (lf 87970862596116) (lf 1204363)) (node (lf 7046766629) (lf 126450682986503) (lf 14765719640) (lf 7046766629)) (node (lf 114912724082829) (lf 102266661453876) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 1022401787740766228) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 114359276273686) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 12080021532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573321) (lf 113263388508236) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 15235072038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810731505810817156) (lf 126452763508764) (lf 1044957170078908448) (lf 810731505810817156)) (node (lf 34638710399027) (lf 1135030259721961500) (lf 34638710399027) (lf 34638710399027)) (node (lf 48934106603545) (lf 9298086856935755857978) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813719) (lf 12483338298) (lf 855785088431390776) (lf 2214813719)) (node (lf 112163408068740) (lf 117653516222508) (lf 112163408068740) (lf 112163408068740)) (node (lf 123709890961569) (lf 1144050653250650196) (lf 123709890961569) (lf 123709890961569)) (node (lf 3449251) (lf 5682272792713718054926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3440973) (lf 972858889278554132) (lf 188423)) (node (lf 3959791659) (lf 1117015861816655968) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 837768493448773684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 1022405086409916438) (lf 2056431) (lf 2056431))) (node (node (lf 927820697673220230) (lf 3482023) (lf 999895884634652698) (lf 927820697673220230)) (node (lf 3959857203) (lf 14362001436) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 136353267253326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 15235219512) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 1105964) (lf 11006345252) (lf 1677910037)) (node (lf 33539064504349) (lf 11677319212) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509769) (lf 9372026955618059157562) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 693631312455745548) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509830161) (lf 15436144742) (lf 1044939574134423612) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 1144052852273938476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1144040757645852772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 87970459942926) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3490133) (lf 8560262109091584475156) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 1144040757645852679) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609573945487) (lf 1116991671688134708) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 124809334964250) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 3375485) (lf 114359544709146) (lf 10805715087)) (node (lf 29140480991253) (lf 1135009369000722460) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 138552827412566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 1022431477910601798) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 11678031918) (lf 120957419618342) (lf 14563877013)) (node (lf 17114325179) (lf 1135006070465789996) (lf 17114325179) (lf 17114325179)) (node (lf 190221015138330) (lf 9371981929517390020684) (lf 190221015138330) (lf 190221015138330)) (node (lf 2089211) (lf 90169349013516) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 918836587491065914) (lf 108864402407486) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 131953073193006) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1022399588180606988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 1044913185855340558) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 693635710502256660) (lf 548875)) (node (lf 783718705347707014) (lf 113258623828046) (lf 999917877820325958) (lf 783718705347707014)) (node (lf 13893197963) (lf 8486466139891008454702) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 1022405085873045518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3375457) (lf 101165136543766) (lf 10403029131)) (node (lf 105015240155279) (lf 6711246876) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 9372080995515052818484) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 1022435873675477028) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 98959536390151) (lf 990896382364074016) (lf 12013723795)) (node (lf 1405154423310975000) (lf 6711574556) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 138555109113976) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 2056412) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 98962757812231) (lf 990899681972748336) (lf 33537319477275)) (node (lf 14161600707) (lf 1080966172666970156) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1144037459110920276) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884563640382) (lf 114358605185036) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3350935) (lf 990882087907393556) (lf 1597587)) (node (lf 11342766245) (lf 136347495596039) (lf 1818844) (lf 11342766245)) (node (lf 121510062301381) (lf 117659824472116) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 1022418280415428628) (lf 909387) (lf 909387))) (node (node (lf 79174300680324) (lf 3342697) (lf 1044957169407819798) (lf 79174300680324)) (node (lf 62125695688721) (lf 98961684070428) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 13691027532) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 936845486160740400) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966248267908) (lf 131948911755271) (lf 7674638258362913259556) (lf 98966248267908)) (node (lf 11584834534455804051482) (lf 139646433263644) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769429) (lf 1080966172667183162) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 7674512144379207122956) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128791) (lf 13691314252) (lf 108863999754296) (lf 4228128791)) (node (lf 56630687948871) (lf 139646433132588) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 1035945568885309526) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3408207) (lf 9932603412) (lf 1237127)) (node (lf 11745452171) (lf 131950455947364) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 9371783757939645825076) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 124809469149206) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 3424627) (lf 101165404979226) (lf 1187857)) (node (lf 3959840787) (lf 16107044892) (lf 3959840787) (lf 3959840787)) (node (lf 696403) (lf 15033172052) (lf 696403) (lf 696403)) (node (lf 958547) (lf 124808529051708) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 8926167084) (lf 990899681167441956) (lf 2214797333)) (node (lf 68723570860061) (lf 1080959575597105196) (lf 68723570860061) (lf 68723570860061)) (node (lf 136903762043033) (lf 927853679062138956) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 999883789067042828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123156108083344) (lf 16107233392) (lf 1044942872669356092) (lf 123156108083344)) (node (lf 1646665) (lf 810743596075876398) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 1144050653250650212) (lf 65427854647335) (lf 65427854647335)) (node (lf 3326229) (lf 90169483231246) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3424599) (lf 14765162516) (lf 1384581)) (node (lf 26941189349415) (lf 1144046255204073479) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 1008905279289163828) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517101) (lf 15234973722) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 3473789) (lf 14765211674) (lf 11879456909)) (node (lf 33538661720085) (lf 963882476215304220) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 131956428636256) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 1044959921408114758) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 95666437783598) (lf 8560172046994641551398) (lf 7969822190145161576596)) (node (lf 12819308721) (lf 13825065004) (lf 12819308721) (lf 12819308721)) (node (lf 15034196172) (lf 113256409235534) (lf 15034196172) (lf 15034196172)) (node (lf 1711436585663037500) (lf 990888684440387596) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88255274378863047984037892) (lf 102263641899066) (lf 14765506622) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 837765193840148526) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1022408384273760268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326245) (lf 104463134605326) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 999883789603913748) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144027563506122759) (lf 127556637229126) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1116988373153382446) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 1022431474152505358) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3514795) (lf 990896381692985366) (lf 11476787339)) (node (lf 105015105872015) (lf 138546786959388) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 117660227125306) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 15235055652) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 112159112134684) (lf 107762877497376) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 138546787287068) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 918836584202731578) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 15570108515) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 1116991672560844852) (lf 990906279042613296) (lf 18143888187405)) (node (lf 55531042054213) (lf 112155823800364) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 139646433263700) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555360443678910) (lf 14899314700) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 172037) (lf 3227973) (lf 990888684977258516) (lf 172037)) (node (lf 11879653541) (lf 117656670470230) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 131953475846196) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 1022425976996937748) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3457387) (lf 7010483408616565243930) (lf 1171471)) (node (lf 11879702697) (lf 1080962874132037660) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556881) (lf 138552156323916) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 15235153968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 138547391594524) (lf 7969822192339821985828) (lf 10256777027746147745798)) (node (lf 105015911276699) (lf 1144040757645852700) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 9371909862027747311674) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8559955859918876213260) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228079631) (lf 1089620) (lf 14765457464) (lf 4228079631)) (node (lf 98531217821735768226848774) (lf 1135030259721961516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013430876934635680) (lf 9372026971011221946454) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326217) (lf 5903651735997144842254) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3211601) (lf 7969876226739257507860) (lf 598033)) (node (lf 26941055131685) (lf 138547525812324) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920481182758551566) (lf 8855355988668131672116) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023323630321834) (lf 16845553686) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 3375481) (lf 1044919782925107226) (lf 5435957263)) (node (lf 12148170899) (lf 918836583665713180) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 16643981396) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 811068) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 131950321729580) (lf 122060555976740) (lf 5972959257)) (node (lf 68723570745373) (lf 837768490630152236) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008925627905540248) (lf 1144026463994544204) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 7010483400919983849484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422855203) (lf 16644104312) (lf 120960775290940) (lf 3422855203)) (node (lf 7047028807) (lf 102266258800686) (lf 7047028807) (lf 7047028807)) (node (lf 135805726957799) (lf 9298276032309361573990) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490077) (lf 7305703364793423233038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646737) (lf 3211609) (lf 7010456384819777716246) (lf 1646737)) (node (lf 34637904994319) (lf 1144052852743716988) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1080962874132430900) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 124809335013408) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 3383707) (lf 738678303845810208) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1117004865827602460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 15435874404) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 124809335406672) (lf 2056371) (lf 2056371))) (node (node (lf 3959660571) (lf 1035923580733145134) (lf 118758396592166) (lf 3959660571)) (node (lf 104465954111648) (lf 819244) (lf 104465954111648) (lf 104465954111648)) (node (lf 138553499295948) (lf 1144027563506171982) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 7674674273965792755724) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 810740302977712260) (lf 1144016568860000314) (lf 990900782826569796) (lf 810740302977712260)) (node (lf 15638143177) (lf 918829987132964910) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 1130511268005314572) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440941) (lf 107761669537806) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7010483405318030360596) (lf 1138823)) (node (lf 3825541159) (lf 6711574533) (lf 14899871824) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 9298194936729743179822) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1117020816129196200) (lf 1044959917650018318) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 990900779739562006) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 918829986595848220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 131953878499386) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 936839988602601510) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 9060384796) (lf 118757993938976) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 1080981565829988380) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 9371864826031473524794) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 990869992742436876) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 1144013270325116980) (lf 1044956071641022512) (lf 10477894764999764770828)) (node (lf 97926681115941660810297348) (lf 1144026463994478636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 1144040757645852756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 990873291411587086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3211591) (lf 7010591491709087449108) (lf 1220741)) (node (lf 15637815465) (lf 1080981567373705302) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 7527109350565335220276) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 1044959918052671508) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 87971265249306) (lf 81605370723237347941498886)) (node (lf 16174686377) (lf 12482723868) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966728) (lf 123159127523406) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 1022431476971077688) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963853893275631750) (lf 95666437472300) (lf 972867685371576356) (lf 963853893275631750)) (node (lf 1126004372998013082) (lf 1135043453861691420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103972048137830297584173080) (lf 1116994970223149114) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 66528440164409) (lf 999881590043754508) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1318945) (lf 1089636) (lf 936853181466918972) (lf 1318945)) (node (lf 118211393151171) (lf 1144040757645852716) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 1080987063388242016) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 84671925010446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 990900779605344276) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1080990363466727526) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 963869282075836468) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 124804905009178) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 3473785) (lf 104463939911706) (lf 3288604689)) (node (lf 31339638579237) (lf 1008908577555300380) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 14362116182) (lf 46734814781461) (lf 46734814781461)) (node (lf 13651122103079349665842) (lf 124809335308356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416393367) (lf 139646903238700) (lf 990888686185218086) (lf 12416393367)) (node (lf 69823216705583) (lf 963869282075574316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454455960) (lf 1135019264605716556) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9187586568371679461560) (lf 738667308729532428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476967587) (lf 16912539772) (lf 1802300) (lf 11476967587)) (node (lf 5973352521) (lf 117659421818926) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 9372081028500401651824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 7305739393590442262542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7379454317793767374980) (lf 3342681) (lf 990879889018322966) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 98959536521244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 8855473082258443518004) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 16845635616) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 3506559) (lf 990888685782564896) (lf 1812111379)) (node (lf 134702591025317) (lf 1008919572671741980) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 17046683748) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 16846028880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102264984453258) (lf 1144009971790233646) (lf 101166881374256) (lf 102264984453258)) (node (lf 104465954111648) (lf 16912449580) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202699579599) (lf 9371981930616901648462) (lf 140202699579599) (lf 140202699579599)) (node (lf 139105000128732) (lf 120955674787852) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 56628003282983) (lf 963882479369502796) (lf 8560262135479863541828) (lf 56628003282983)) (node (lf 630859) (lf 9298086850338686091310) (lf 630859) (lf 630859)) (node (lf 62129454227497) (lf 124809334849548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408175) (lf 118756785979406) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 990874391325884436) (lf 155655)) (node (lf 10847144907794660253702) (lf 1135019265209892940) (lf 127556503011396) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 1116988373153251374) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205487591464) (lf 1022398488803180558) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5033271307) (lf 3490139) (lf 91269531746326) (lf 5033271307)) (node (lf 97318524510351) (lf 5637505052) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 9298239976024551850036) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1022424878559035428) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 95666437472284) (lf 120957016965152) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1144027563506122780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 136355548954736) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 16846094424) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 963869285229969460) (lf 11811651632) (lf 102264984453258)) (node (lf 13624713411) (lf 963872580610506796) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621446862) (lf 1135024762163740756) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1720444884563640382) (lf 104463000387596) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3522875) (lf 738671706776043540) (lf 1335435)) (node (lf 3825606697) (lf 126452897726548) (lf 14899937368) (lf 3825606697)) (node (lf 121509793849541) (lf 112162266251316) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 1022405086275698708) (lf 893003) (lf 893003))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 118757322850326) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 837768490630152220) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 13690896460) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 16845684774) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 126452897726492) (lf 14899478560) (lf 83572884127876)) (node (lf 34638710399019) (lf 126450683117596) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287348809) (lf 9371873833230728282170) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 6789068428839538032652) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813711) (lf 12482723847) (lf 120958627577912) (lf 2214813711)) (node (lf 112163609419908) (lf 123151745450028) (lf 112163609419908) (lf 112163609419908)) (node (lf 123709890896033) (lf 1144052852273938516) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 5903633721598635327502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3457357) (lf 120956211658772) (lf 319495)) (node (lf 3959808043) (lf 126452763508836) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 8855274923874838855732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 1022425977131155478) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 96767358402586) (lf 7600842263877932630150)) (node (lf 3557187619) (lf 15033171996) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609772716176) (lf 138552290541646) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 16845832248) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797335) (lf 102263507337260) (lf 990896382632509476) (lf 2214797335)) (node (lf 68723570860085) (lf 918829986595848236) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930391) (lf 9298276008120105762874) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 7010456379322219577356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756950164750401552) (lf 16107044869) (lf 12751192124) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 98967723868206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1135039055815114852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 738668408241160206) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3539285) (lf 118757188632596) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1144040758250029158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967695) (lf 1144013269855010868) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 138003608715290) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 3391869) (lf 118757591285786) (lf 11879456911)) (node (lf 33538930286629) (lf 1144016568389681180) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486509076) (lf 139652339056726) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007219) (lf 1022435875957178438) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 11677319175) (lf 11140562982) (lf 12416458905)) (node (lf 17114325167) (lf 1144013269854748716) (lf 17114325167) (lf 17114325167)) (node (lf 190221015138330) (lf 9372026965513663807564) (lf 190221015138330) (lf 190221015138330)) (node (lf 2056379) (lf 7674593209172499939340) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 918836583665713159) (lf 114361960628286) (lf 1351717)) (node (lf 14564270279) (lf 136351119769646) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022401787203895308) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9529950222) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 7010456383720266088468) (lf 548883)) (node (lf 8486285992611741450374) (lf 113255335444487) (lf 118760544075846) (lf 8486285992611741450374)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 124804099702798) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3408225) (lf 120956345876502) (lf 11476770955)) (node (lf 131404458762415) (lf 126450682658844) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395921) (lf 112162668904506) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 124809335046180) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 98965106622492) (lf 999903581618815008) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 126450682986524) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 139654620758136) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 1818723) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944730714125) (lf 98965107015732) (lf 8560172052492199690288) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1116994970222805036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769360) (lf 126450683117652) (lf 193520556769360) (lf 193520556769360)) (node (lf 140204310257855) (lf 118756651761676) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3547567) (lf 999889287162134548) (lf 1597603)) (node (lf 11879653543) (lf 138547391594580) (lf 15571058792) (lf 11879653543)) (node (lf 130306155323589) (lf 123157382692916) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 81370504724500) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3359083) (lf 14899396630) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1008905279020367900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 126457528238156) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 124809335144496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 136348368306204) (lf 990888686051000356) (lf 1237015)) (node (lf 11584834534455803985946) (lf 1080990361923141660) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287332377) (lf 1116994970223018042) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128783) (lf 13825515598) (lf 114361557975096) (lf 4228128783)) (node (lf 98530627489893313900199942) (lf 117654455762988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764448) (lf 8855473100950141190230) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 990874390923231246) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3440975) (lf 990896381558767636) (lf 1368199)) (node (lf 12550758563) (lf 136348368306276) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 918833285667848244) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 138003608682518) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 3473779) (lf 855768595756974106) (lf 1140973581)) (node (lf 11289668610479358230546) (lf 16643981340) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 712787) (lf 819284) (lf 712787) (lf 712787)) (node (lf 958515) (lf 124809065988156) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 5637505031) (lf 107763145932836) (lf 3825410069)) (node (lf 33538661785629) (lf 1116988373152940076) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904298930377) (lf 963882476215369804) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 8559982881516640485388) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1335331) (lf 16643981317) (lf 13153894460) (lf 1335331)) (node (lf 4899528773) (lf 810743597149618222) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1144052852273938532) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 7674593210272011567118) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3473751) (lf 14899380244) (lf 1646725)) (node (lf 26941189349391) (lf 1144050653720461432) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491791) (lf 8855446060660679245876) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177933) (lf 16845586458) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 3506557) (lf 1044957169676255258) (lf 14026940557)) (node (lf 64324987297813) (lf 1008918473160097820) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 136354475212896) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 15235334214) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 963865986695086126) (lf 108862791794726) (lf 1269787)) (node (lf 12819308705) (lf 688172) (lf 12819308705) (lf 12819308705)) (node (lf 16913268957) (lf 1080977167783460942) (lf 16913268957) (lf 16913268957)) (node (lf 208915598835772) (lf 8560081960708442816524) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 88255274414894044026257412) (lf 1035930177802911802) (lf 14899724350) (lf 88255274414894044026257412)) (node (lf 15638012101) (lf 837765194913890350) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1022418279878557708) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162407) (lf 7674728318260832927758) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 8559982885914686996500) (lf 1204357)) (node (lf 1384489) (lf 117656670355540) (lf 999917878491414608) (lf 1384489)) (node (lf 59928551661581) (lf 1144009971320258606) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465800) (lf 1022435872199081998) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624270987) (lf 3375461) (lf 999903580947726358) (lf 13624270987)) (node (lf 131403384938639) (lf 139646432804892) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553310987325458780586000) (lf 123157785346106) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 16845668388) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 112159246352412) (lf 108862389141536) (lf 1220629)) (node (lf 12416622745) (lf 139646433132572) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 918836585276473402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 15571116136) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477269) (lf 1135006071070359604) (lf 114361021104176) (lf 33537319477269)) (node (lf 55531042086981) (lf 963882476215304236) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 1080990361923141716) (lf 123710025212121) (lf 123710025212121)) (node (lf 1148555360443547838) (lf 127552744914956) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 303109) (lf 3260741) (lf 8560081965106489327636) (lf 303109)) (node (lf 12416524453) (lf 117654455762951) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 136351522422836) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164704931299370) (lf 1022431474555158548) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3154255887) (lf 3506539) (lf 7969714100451206758426) (lf 3154255887)) (node (lf 11879702673) (lf 1116991671687872540) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579089) (lf 139651667968076) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 16845766704) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879251) (lf 138547525812252) (lf 101166076067876) (lf 118207768879251)) (node (lf 105015911211163) (lf 1117024657037197340) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 9298167921729048674362) (lf 66526963769369) (lf 66526963769369)) (node (lf 1144050661371723990) (lf 81373255860236) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4228046863) (lf 688135) (lf 14899675192) (lf 4228046863)) (node (lf 118211393167559) (lf 138546787418156) (lf 118211393167559) (lf 118211393167559)) (node (lf 827491) (lf 9298276023513268551766) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 7010456380421731205134) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3244369) (lf 999906879348441108) (lf 335897)) (node (lf 24741897609229) (lf 139646903238756) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758518798) (lf 9371864822732938641460) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941613) (lf 1022405086678351898) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 3408249) (lf 10335256602) (lf 2214731789)) (node (lf 12550824099) (lf 927843783054671900) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 16912449620) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1859644) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 136348368306220) (lf 1044956070835716132) (lf 5973155865)) (node (lf 11658617006051033448476) (lf 918833285130780716) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1117015867454570648) (lf 9298167931624653324364) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 7969714092754625363980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2886000675) (lf 16912449541) (lf 122060286918716) (lf 2886000675)) (node (lf 5436416069) (lf 112161863598126) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288199) (lf 9372063008604333998182) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522845) (lf 7674638246268285353998) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384601) (lf 3227993) (lf 990876590483390486) (lf 1384601)) (node (lf 25841409253391) (lf 1144052852273938439) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 1116991671688265780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 138003608764448) (lf 8523751535) (lf 8523751535))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 990882088712699936) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 1135019264605519900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 16107044964) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 124809469624400) (lf 1859795) (lf 1859795))) (node (node (lf 221203) (lf 1080959577006932014) (lf 14765309990) (lf 221203)) (node (lf 12752191664) (lf 15435874348) (lf 12752191664) (lf 12752191664)) (node (lf 123710025162959) (lf 963883576666538062) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104664527069) (lf 101164465455116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98967120789636) (lf 1144016568994218042) (lf 999907982081310788) (lf 98967120789636)) (node (lf 1663051) (lf 918829988206706734) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1022425976460066828) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7969714097152671875092) (lf 1204359)) (node (lf 7046766631) (lf 8926298196) (lf 127557308317776) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 9371981913024715604014) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579047833768) (lf 15234875406) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3506533) (lf 108861718052886) (lf 1155085)) (node (lf 8781442908838841073806) (lf 927837185984806940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 136351925076026) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 1022431475763118118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980732527781374738436) (lf 117656670355484) (lf 122060555943968) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 1135024762163740700) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 927843783457488954) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 78074720927756) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020867438799962132) (lf 1144013269854748679) (lf 14765391920) (lf 10478020867438799962132)) (node (lf 918844288368394372) (lf 113255335444524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179297) (lf 1117024657037197396) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 999880490666328078) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3260743) (lf 101165002326036) (lf 1351813)) (node (lf 15637881001) (lf 1117010363385823237) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 7600896326860307644468) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 15234924564) (lf 1941707) (lf 1941707))) (node (node (lf 113811198713999) (lf 3408241) (lf 738675005310926874) (lf 113811198713999)) (node (lf 16174686353) (lf 13690830876) (lf 16174686353) (lf 16174686353)) (node (lf 8265082710607389065360) (lf 13825245262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 1022435875017654328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117657945956486) (lf 95666571690028) (lf 120957285400612) (lf 117657945956486)) (node (lf 1126002723126591642) (lf 1144050653250650140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103972048106303450790821912) (lf 1135009369001066554) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66527500640313) (lf 82472767504396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830105) (lf 1106020) (lf 972881979022753852) (lf 2214830105)) (node (lf 127007486173379) (lf 1135039055815114796) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 9298240000213807661152) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 7010483402019495477262) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1106053) (lf 3391829) (lf 999907978860085268) (lf 1106053)) (node (lf 33538393350157) (lf 1117019160351539302) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945543) (lf 1008905279020630068) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 1022425977399590938) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 3506553) (lf 108861986488346) (lf 5436088337)) (node (lf 31339638579221) (lf 102261292744732) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 126458199326806) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 1044959921273897028) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 139647037456428) (lf 96768163708966) (lf 14563877015)) (node (lf 8523341883) (lf 1008905279020367916) (lf 8523341883) (lf 8523341883)) (node (lf 23220338762) (lf 1144026463994675276) (lf 23220338762) (lf 23220338762)) (node (lf 1121531562716496056) (lf 7231862344203410636812) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013838499) (lf 17046741118) (lf 1818684) (lf 12013838499)) (node (lf 7047094345) (lf 123156980039726) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 9372081032898448162936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 999900281875922958) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3359067) (lf 999887088273063958) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 360476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 9150620987438333214772) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 1022408385884373028) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 3539327) (lf 96767761055776) (lf 3422724115)) (node (lf 828761849185206420) (lf 113256409186332) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 131956831289446) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 124809335472216) (lf 2007157) (lf 2007157))) (node (node (lf 10403070090) (lf 12080685108) (lf 855780690384879664) (lf 10403070090)) (node (lf 12349472928) (lf 17046683692) (lf 12349472928) (lf 12349472928)) (node (lf 1144037465621446862) (lf 9372026966613175435342) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139105000063196) (lf 122055186415628) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 56628003266595) (lf 112159112331340) (lf 118760409858116) (lf 56628003266595)) (node (lf 647243) (lf 963865983540953134) (lf 647243) (lf 647243)) (node (lf 66527500738633) (lf 124809469067276) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440943) (lf 14765113358) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155659) (lf 3309873) (lf 82473304375316) (lf 155659)) (node (lf 127005338443943) (lf 1144026464464650316) (lf 990906280519008326) (lf 127005338443943)) (node (lf 13758980235) (lf 1135002771931168814) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1022399588314824718) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033287691) (lf 3539291) (lf 999895884366217238) (lf 5033287691)) (node (lf 105015240155303) (lf 117653515894812) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 9372026952319524274228) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1130511269615927332) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 95666571690012) (lf 122056528592928) (lf 14161191059)) (node (lf 1098979476296204436) (lf 117653516222492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 138554572243056) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 127558584336488) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236565) (lf 1008905281503756340) (lf 990896383437815856) (lf 18143888236565)) (node (lf 14161584323) (lf 1008908577555300396) (lf 14161584323) (lf 14161584323)) (node (lf 139652943757518) (lf 1144031961552699476) (lf 139652943757518) (lf 139652943757518)) (node (lf 210015244697662) (lf 8560172032700990390284) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1597579) (lf 3244349) (lf 7010501419716539875348) (lf 1597579)) (node (lf 7046832169) (lf 131950321729620) (lf 127557845188696) (lf 7046832169)) (node (lf 112713566560397) (lf 113261777895476) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 1022407285298987028) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 122060555862038) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 918833285130780700) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 117661435084876) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 124806381404208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 131948911755269) (lf 127554087092256) (lf 810731505810817156)) (node (lf 34638710399003) (lf 131948912345116) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 963872580610719802) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 666609714691473420) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128795) (lf 12483354682) (lf 12348522552) (lf 4228128795)) (node (lf 1630279) (lf 131948912214060) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8486511197877514797142) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 6124994650483552600078) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3490125) (lf 122055723286548) (lf 581639)) (node (lf 11745452195) (lf 126452897726564) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 9150422829054728552500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 1022431474689376278) (lf 1958059) (lf 1958059))) (node (node (lf 927837190414786694) (lf 3359091) (lf 828746997858500634) (lf 927837190414786694)) (node (lf 3557187603) (lf 819228) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 139651802185806) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 124807723647036) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 112159112134700) (lf 999903581887250468) (lf 3825410071)) (node (lf 33539064438813) (lf 927837185984806956) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509721) (lf 9372062984415078187066) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496542763149099064) (lf 7969687071156861091852) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813465) (lf 16107217008) (lf 120959432949820) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 6862999539014284247086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1144046255204073572) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7674584203072756809742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3359063) (lf 122060555845652) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1135039056419192944) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439695047) (lf 963869283015376948) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 3416479) (lf 122060555894810) (lf 14026940559)) (node (lf 33538930286613) (lf 927853678659469340) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 15033204832) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 124809335324742) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 11678048302) (lf 990896382766727206) (lf 14563942553)) (node (lf 140200551866543) (lf 12482723884) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103322218701) (lf 9372081008709192351820) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 7231916387398939181068) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 102263507550266) (lf 118760007204926) (lf 55528894341157)) (node (lf 15638012103) (lf 138550143057966) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022405085738827788) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 990896381156114446) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 7969687075554907602964) (lf 548899)) (node (lf 1035920284480454790) (lf 113258623959118) (lf 14765572166) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 1035923578652753966) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915945) (lf 1022425976594284558) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3473761) (lf 122055857504278) (lf 13624254603)) (node (lf 131403519221903) (lf 131948911886364) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 113262180548666) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 1044959919126413348) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 1089564) (lf 104464342564896) (lf 12013756563)) (node (lf 1405189058262794264) (lf 131948912214044) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061571270) (lf 139654889193596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 1859806) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025429) (lf 1035926879268028468) (lf 107763951239216) (lf 33537051025429)) (node (lf 1613893) (lf 1144016568389681196) (lf 1613893) (lf 1613893)) (node (lf 193520556769312) (lf 131948912345172) (lf 193520556769312) (lf 193520556769312)) (node (lf 140203773386943) (lf 122060555780108) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 139646903238740) (lf 15571075176) (lf 12416524455)) (node (lf 114912724033677) (lf 12080414772) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 124804502355988) (lf 811083) (lf 811083))) (node (node (lf 112159649513604) (lf 3391851) (lf 127553416003606) (lf 112159649513604)) (node (lf 11216124826914795094032) (lf 98962757812252) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579145) (lf 131955086458956) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 138003608895536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838675991) (lf 136347495137287) (lf 96768029491236) (lf 5838675991)) (node (lf 11584825526706189451290) (lf 1117019159478976540) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426865737) (lf 1144016568389894202) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 990873291277369356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127759) (lf 13825531982) (lf 118759604551736) (lf 1812127759)) (node (lf 98531217785703672605851654) (lf 1117010363385823276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 9150621006130030886998) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260681) (lf 999881590177972238) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3457359) (lf 999903580813508628) (lf 1630343)) (node (lf 12550758539) (lf 136347495727111) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 7896125296833490157620) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056363) (lf 1044959918186889238) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 3506547) (lf 120956614311962) (lf 2214731791)) (node (lf 12550840499) (lf 16912449564) (lf 12550840499) (lf 12550840499)) (node (lf 680003) (lf 15435874388) (lf 680003) (lf 680003)) (node (lf 974947) (lf 15235514428) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 117656670355500) (lf 114360215797796) (lf 5972893717)) (node (lf 68723570810925) (lf 1135002771930857516) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904298930329) (lf 112156897607756) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 84671790792716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2617548835) (lf 16644087928) (lf 13288128572) (lf 2617548835)) (node (lf 5436416071) (lf 8855247898978539700270) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 9298240003512342544486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293463) (lf 990883187016384526) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3490135) (lf 127553281785876) (lf 1253521)) (node (lf 34637904994343) (lf 1144050653854679160) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 9298167918430513791028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 1022407286104293408) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 3539325) (lf 14899429402) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 112156897542172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713690646) (lf 138553498501216) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056419) (lf 16845946950) (lf 2056419) (lf 2056419))) (node (node (lf 3959660571) (lf 963865986829303854) (lf 990906278371524646) (lf 3959660571)) (node (lf 12819243169) (lf 14362001452) (lf 12819243169) (lf 12819243169)) (node (lf 138553499295948) (lf 1117005965339295822) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598770236) (lf 96766418878476) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 88255274414894044227608580) (lf 1135009369605242938) (lf 127556100358206) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 8855274920576303972398) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 124803965485068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 999906878945787918) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 84672327663636) (lf 1335429)) (node (lf 2751782949) (lf 117653516222471) (lf 1044956073788506192) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 8855473078959908634670) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117024664621465768) (lf 124809334865934) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3391845) (lf 104463671476246) (lf 11476885643)) (node (lf 131404458745999) (lf 810743593928343580) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 12483067962) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718383) (lf 124805710315558) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 113258757996572) (lf 990906277968871456) (lf 46731190542357)) (node (lf 16711622837) (lf 117654455762972) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 8855355991966666555450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 16846225512) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 1135006071204577332) (lf 990910677089189936) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 1080976068271767596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 1117019159478976596) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555359906676926) (lf 666610814203101198) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 565253) (lf 3342661) (lf 96766955749396) (lf 565253)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 138550545711156) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 1022435872601735188) (lf 1958125) (lf 1958125))) (node (node (lf 5301739535) (lf 3539307) (lf 990879889286758426) (lf 5301739535)) (node (lf 16174686383) (lf 1135006070465789980) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353737) (lf 13825114190) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 124806918275128) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83573018345606) (lf 139646903238684) (lf 855774093315112996) (lf 83573018345606)) (node (lf 1126004372998078634) (lf 1135039055815114780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103972048137830297584173128) (lf 9371954898024021098554) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2039929) (lf 5682272791614206427148) (lf 2039929) (lf 2039929))) (node (node (lf 1288063580436119574) (lf 14362386518) (lf 127555697705016) (lf 1288063580436119574)) (node (lf 127007486189767) (lf 139646433263660) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 9372081014206750490710) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 990876589946519566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3260753) (lf 8560172037099036901396) (lf 598041)) (node (lf 33538124898317) (lf 139647037456484) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920480632667160590) (lf 9298086853637220974644) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 1022418280818081818) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 3424633) (lf 990896381961420826) (lf 3288473613)) (node (lf 12550824083) (lf 102260219002908) (lf 12550824083) (lf 12550824083)) (node (lf 117661905731730) (lf 17046683732) (lf 117661905731730) (lf 117661905731730)) (node (lf 811059) (lf 2056252) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 138547391594540) (lf 14899511332) (lf 10268893333)) (node (lf 1564735) (lf 927840484519739436) (lf 1564735) (lf 1564735)) (node (lf 1117012018962432152) (lf 1035940071327170636) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 990879888347234316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422871587) (lf 16912523388) (lf 14496235580) (lf 3422871587)) (node (lf 5973286981) (lf 113261375242286) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 9372081023002843512934) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 990888684574605326) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646745) (lf 3277145) (lf 84672461881366) (lf 1646745)) (node (lf 34637770711055) (lf 1144052852877934716) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1135006070466183220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 1044959918857977888) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3441023) (lf 90170691190816) (lf 1204243)) (node (lf 101716973740197) (lf 1144026463994478620) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 16643981412) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 1044959922079203408) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1116988374025961518) (lf 14899527718) (lf 221195)) (node (lf 12752191648) (lf 16107044908) (lf 12752191648) (lf 12752191648)) (node (lf 140202833862871) (lf 9298167932724164952142) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703836) (lf 855760899175579660) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98967322140804) (lf 927853682350473292) (lf 999913479639531588) (lf 98967322140804)) (node (lf 5302231115) (lf 9298077843139431333934) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 1022431474018287628) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 114358739402766) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 990879888884105236) (lf 1335431)) (node (lf 3288670245) (lf 6711574535) (lf 122060556402776) (lf 3288670245)) (node (lf 114912724082885) (lf 9372026949020989390894) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621220008) (lf 16845488142) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 24740957921293) (lf 3359079) (lf 990906277297782806) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 95663149137948) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 138550948364346) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 138003608813606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 117656804573212) (lf 1044956070567280672) (lf 83418980840614172431630340)) (node (lf 1116994424494424216) (lf 1144031961552699420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 48934106603593) (lf 8855364999165921312826) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799962124) (lf 1144013270459334708) (lf 14899609648) (lf 10478020867438799962124)) (node (lf 918844288368394372) (lf 1135020364117164076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025113761) (lf 1144046255204073556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293443) (lf 8559955861018387841038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3342663) (lf 855765297222090772) (lf 1613957)) (node (lf 1400875) (lf 1144031961552699399) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 837768492375031860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 16845537300) (lf 1941675) (lf 1941675))) (node (node (lf 113811198697611) (lf 3441009) (lf 999889287564787738) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 13825064988) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 126457662455886) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 138003608961080) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657878806662) (lf 98964972404780) (lf 122056797028388) (lf 117657878806662)) (node (lf 9224227823600260169882) (lf 1144052852273938460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 1144016568390025274) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 5903651734897633214476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509830173) (lf 15435874309) (lf 120959030247484) (lf 6509830173)) (node (lf 127008023109831) (lf 1144046255204073516) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 9372026976508780085344) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 990879888481452046) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3424597) (lf 999913476418306068) (lf 1187975)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 98962758074420) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 1022431474957811738) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 3187075) (lf 990906277566218266) (lf 5436219409)) (node (lf 33538661834789) (lf 1080966172666970140) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308436063486623812) (lf 131955757547606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 15235317828) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 810743599364210734) (lf 101166210285606) (lf 10805780629)) (node (lf 8523341871) (lf 98962757812268) (lf 8523341871) (lf 8523341871)) (node (lf 23220338714) (lf 9150621000632472748108) (lf 23220338714) (lf 23220338714)) (node (lf 1121530463204868280) (lf 7674584201973245181964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476983971) (lf 17046683655) (lf 15570108476) (lf 11476983971)) (node (lf 7047159881) (lf 11677761582) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022395190134030348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 101164599672846) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 87970996813846) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 102258474057756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 9298194940028278063156) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 1022418281489170468) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422773267) (lf 1105925) (lf 101165807632416) (lf 3422773267)) (node (lf 1098979476296319140) (lf 1080977167783411740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415303) (lf 136354877866086) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 124809469689944) (lf 8389599349) (lf 8389599349))) (node (node (lf 12483518610) (lf 837768495663366196) (lf 120958090706992) (lf 12483518610)) (node (lf 1597507) (lf 918836583665713196) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 9372081009808703979598) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548161054703836) (lf 9395732492) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10846892702916925472774) (lf 1035940073407561804) (lf 122060556238916) (lf 10846892702916925472774)) (node (lf 614467) (lf 1008901980485746734) (lf 614467) (lf 614467)) (node (lf 66527500738601) (lf 1044959917515800588) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 1044957168870948878) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a49d253b18a824b3602d92cd10ed4eb69d687aca75f21d49d6c8d110a91f9646887e4a757295452b807aa753039c03d53a782d201ea0c0c2b706f505fe0c0802302fd4e9615e82bb00f54e8e121834906594e86346829ea73f48f438486250ed1159619688250ac94e760df8590a62b0b5c16a9314a65f1d8c34b932e904b20944168886a7371d8c397868f0f254a062c8887da50221f29b3d3670f254be646c886a8983130445748ad8c6a1a9c97c88aca733224c42853978b7e455a9cac0f300f54a4e0b99292a72720b44125391918622929c7c3bf0bb94e36478881b0f0a4e2e3698328a71322342c75387a50e238a9c2c1790ac149fe3b2927ea707239c446484991e621229c0c7230cf61e0a9bfc0e501854df61d585cca6132244984537b812205f293fd27f066d1de63358778a6f302841ca841aa6ef127c239532987da01ea457c87f115e4ca29bac3fd24fb13342ae477b8eca1dec3be86e524f94dce966805aa6e31f7c40ac8d110294dbe05c90009033222440c44ed899a13b29b6c76506ce1e5a3d3c7a70fe14dae33686baa6d319d498f53678dda0cda9b2c6750f054d8e0b2831ea6c31a34360535f916618d29aec6890f214d6e346829aa6b31cc43c85357875648429aac70918c51e863d088e4a6a711fc355535187f648f297ac3fb0cca4bd29a7c76504920d8419d534d8492194a98fc891261221f43c187a70d8e4c7a9a5c8f310f94c262b0855f0c564c2299fc87f11ca4cfa9a4c1bf22494d1e039807703954d1634087888eff1d943bf53438d121e5a9a0c0b91fd1224647888f50f4e1e84471887f267d1e963d28890a67f15842af86250d961da299ec109027d4bc62b7922a8aab199c97845518aa201dc2aa45178eca1cc41b187948a23145c3758510a677102c204802ea6731da497393378e4619ec3c253358b6e1742999c5b90d220efc39985e28ee71c243b953319f0606648e0532f86ce1e4a996c5b90b7a0832995d2410f054c869908634a653157436a8634a64f106496d88410daa4c963d388ad0c694c8e3b8863511c623cc4565321916a1574442c7a511094c7e4718768a63b199498dd31b0ed2238c3d3887d11e249d298dc3fd0d021b1c365878326334c442ae531791ce21fa98ac407080a00ba989c7832623130443f530f805605f2923c3fd248d4c362f385cea6174b9447b53098da21e0a983c5bb0b7a00ba982c7250f0521164618844a607159c337877ca603197423f83f70142106297fc7a711e21e1297ec6a911ca239c45e52fba46e22ea97cc8f311754bde3838768a5eb23d43d0887f11e21e9c47187690d961572979c6750f094bc63b792ef91c64bb63d388f10f054bae124829ea5d30a9c35552e7a5aa23c2972c8d911454b8e12082a704f148fe91f8634a5c32294461886ca5bf18d444188c311654b763198452a5b7157420c92d990fa23cc42052d790fa4b5647988e284fb1e2c969827c8fff230c3ff52d38ffe230c47c41398192031c011806f02714b461058693041d4b3e187805b102e4b3645c87aea5970e0c1e14307807a08ac0ec81f285fb0bf43728306a593013411682870415041e08381050df54b1e1678336a58b00ec38a812aa5871bb437c850ea58313cc27d86faa56300ec0b0807a8baf175c1f392b0a57f07640f852bd88b2166c25e52bb8cda1862918d23125760f1c1e2845d070610fa95dc3e107c610fa918c46724614ae634884030ca54ac602692b0a56f0134117807a8247040c09152b5844a0c2a959c10302c2048a958c20f005a0f12957c5090a0a1bea956c3e308ba130a955c04f07ce01ea954d1270d4a4462953c36b21f902ae01c80aaa54b0db41b891888fc723843f152a1809a4a82951c22b009a076410752a1841e005c03d4003809a08b410840018016000c000805b075a1ea441cc8df10714a7e3b18729252d12b6256807a903b207447387d6a53b4a642b0832b10fa1b3494dc7a711c61dc294cc81b10461e9c3d288e3110a157c2b086cb0c4a1dc294bc69706ca1e4a94ac359017206e2949c32f25231b642b147a383ce0d343d1528f86360c7403d528d87e201ea311c6230ee2238c3d3881b118e0ca431886da8c47188c31386db06524a2e46588d9103d1fce08081288f470e5438680a10b6a171444c87a30fe6210c92d863308354a260378552a50f23cc40d5285a4c21e12941d2670b194a06479888a89831e8447a44bb897601cc260527f8dca1de292dc66924b549562da870f0cc6495293ec63f066d49ee337856aa4f30b3c182527790fa132c1ca87a710b6137a3bfc33906761b9431f877ea4eb1a041fe87830da21572925c171249549ce1ae816f24e30d1c121832ca4df0d340f38119204949b618b8300a4d70fac3aa526982f20cc2933d237111549963b0877aa4c71c2c333834f0ed5498647a925f91ce207292ec32b0da61e1a92dc0a104cd49661618328a4af1d843bc525583ce1712929c47d0b19494643e887f0f4e1e8447188f5249f1da43108782a49b05e4122855f0db20cc2925c3fb0ac149263c388f50f4221fc1fd8669248a491e36a855ca48b1a0c12092438f0a490631a88f5247f239c457523d8996157291dc38307c20e8291cc179065948de47988f0a46b1e9447d52338142067a918c3890791185e12282431699185630a80790c2d) (ReplayFast.packedGroup 6 0x13342af4e878ed64b549c64e659cca470a73dc8c3109d39962df91b89c7f38c47a8818d216138c60c381931e85380e12282c31be70ca460dd29b1035297e26e8c1a94a713d437d48af807600f4457489b85de226c461880e94a3191c3604a2d8ffe2082508d28b0db528162ba85b08ff323cc3fc49ef83ce3a024c6c2171d41256601f920492931a2c25386ba91671a243c948a38d0e177a43ad2d9082d1dc639685450ea91bbe34682b70d7915f645188d91099078e0f18a530c0e17944c687630c9e190c3b2857d08f61ae4377849f0ee221d44ac895a915f0c5c18148758cbe256498d89488ee316d453989ef14be255c50882430e4619ec33183fd115e239c42588a111ea114c2e7878b016609dc0fc829d12f11bbe30385b50ec61d943b886610dde29cc4f78a5f12ae0fec121867b0c6a22cc461888307f648f451646ef8cc217942da87630eca1c1c377887492b300e401e895893cf230c44d49599d6a3a5412d8e028ee3281c4ff89e3140a251c391867b069215522bec1e3007200fc52986070bca26342da87630c9a190c3b286c1088615f432f87070ee221d64f3894b13f228bc5108349048619ec1fd93228ee326a4377c7070cbe00ec01c803d007e16d437986df072a17046f98e311d0e226446c88e90ee2097c1758305127d15f62da8a7313de297c50287230cf60adc33083fb12ae25e4121835b2485150633d85cc898323443d6805a89331264187d3ad00b5078e2be86df0dce294452986130c861304360898d061e25644b786070de61bbc327869b0e6e3bec73d80dd0a821d4c15e807b0a9605740b18e3f0066399477783cf06020adc0fb88750006078a74fc5c31d071dac73ac89911b223a2732ce3f006603741e2802d07063b841ea82b710eb394c0218ec502a20834752821b259d150677d86df0dce25bc73d80dd0e6e1d6478283db02a6162c24c885511a221d42a0853f09ce39941e2802b07063b8426e8e3f02c20492732c4e70ec619343218eef09d2394c788815b00f6039423985869c9b056c03d457d8896263418784c112b2190c3608a510ec61b9c36f82bd274a4a3c3ac854b0a9e15f24b7cbb512de1d623e6c8df0f992e262a7807a92df05945c449598cbe2562464c8e711921b6a4acc64d0092190c02784730ec626bc98d89e08983294c52889590dce1b7c26087590d724a3c7828eb50de21b9c327864300960124026804f1ca6387c752829d1dde145413884e912dd306e60d811d1c3321cc3e1c8e10f85356e1a28b8698ff2d941a28b8e98370f5c2a04c0780b6028c3da87aa97ef21d446889678fbe0712260c4c112b312e49db44c18d72184c260859b13e2012470c8967009a190c3278049053a25647574967809a3a7a260d3b5093e130432180490c9e013414e8eb51c3e3a944acc27112cd13063b1807b0a9615f2187ca530c0e184c4c68a510c86356c36084c10dce1b7c3ac86430c9e1d8c4ed89f10c9a1d944ac830f053a083c0168025005239340c28c7f102b057409b430f84d21b9c36f875913e21d8c34d873701ce01ec0a0854b02ce160475f8eaf1cea089406d82af061e205440249598dce1b7c3ac876312b2276c5fb8e65180e118c7884c0781ce031a5fbc51b1842306c33d87230f1623c447a88f311ce216c43f8c070e1a132c26f855d072a0ff45fb849f17f539964ed82111d4a387c1388eb49c9b27c4255807b0a9616041e2847898ff1d8c2c18e191c9a06bc73249f18a9e265e25c807a92b30d5c4ed895900f6059c1bd495986ae03c41bd44c18c86356c3608a510982276c1ab864f0c86256414f80e7251d25663b18765193e2d7c68744c194a6190c6ad86c10c0e184c4c68a51062e0c740fb84c10eca27c44ac8e83132d13060fb807b096a1d8c5bd8663264e3a0c6458c7f0e461302741c34103ce3a0a993c7651892079c74a44c184861d8c6878cb30cf61e2c1fd84c0a617239c45752e1858630da754c70f1197236446586da8f7f237c3df4d5b94a21b9c36f8d5b0eb20c7475452b78e4619ec23983a70f164c2c2e64ea993b64e926bcc72709d64b842e64d5ba7764ee269ec8530f6b23843da4c7781a64b3a5dac167171303bc03d4b5f86b62f9a529c98d14a2190c35e86bb14a600f401f8f171d2a16fc7704a8b86920d1449f4a5381e61b7c373875704724ef4377864300f64adc02785df13863c5c75285c91ddd263652886431516263411c86130d79294637386430dbe184435d89eb87de1d524c6ca8b277e27ac9e087651dae0af44c649eb95164efc32187650d821af43038a511dae0c5c4f58b89188527ae1a28b5e931b0c5c4c6928f13d20d144c4498d93d60d144c64a5188f61d8c3b28dcd1a7a29445298dc100f60c5c33d84ab096a31dc6bc8d5b176a07dc1fe866904860d04741932704b63aa29e1c0f100f52a2e9df86e70dbe1d5c309861115154f065288a5327494ece0dd837c95173b5c9d98a8b06820d145da53b38c861d944f589e927664f0403d4a8b8de6190c36f8b5f060200ec5458a5300f64e949e0c6c101e20df2545c34906962a2a5afcb5f18ed4efe37986e70eca1b7c76b831d0eb23b140b183011c7e0b9c63b8c4316bf0d245af53bd8dce1b7c3aa81690ead2e261a78b88a7773c2c2ca8f10a77315b478553b7896a4ed62b48f0a8afb15f478853b393d6)) (q (ReplayFast.packedGroup 6 0x37c7edc12f259d3f4e5f18cdf19fa0f1c66080c701723bee1d58ff497c32f8c67e8ec522be3b0c5f0821303be194c63b84031a1232bc1af92f5277d33765f18cdf19fa0f1c66080c701720eac7e9479b8f36004263bc75d0ec61ca43c885790aa52f865f18cdf19fa0f1c66080c701720eac7ed48e58a423342435ccfd1a0e27244e2813d043a172440d873710d6467c8bd9195211246440a383dd078e11ac63b8fd890d717943ae851b19fa172466f872717c619fc135826f11ca34249df88f711b221ac26684ea939b06fc56548e58eba146c66f87630e521e4467a855319a2197c2bc84c9198213ac1fe930b10d1206e67e88059a0a1ebe2f48cf48f5b030401383c4855318749eb82a900f61eb4682861d27bd1eb668285f3027a08445f187ad22be1cf42ab91728f5b33f42fa8cdf044e032c2e4827104de239439e89cd0f5a0544097907e8f5b27244e2805b0f5a1ebc46888b9100a205c40d49cd81c63fd47fd83c70ab216749e7481b85620c2c1bd9263069e238c479881b11e23d4499b8c9b06c63422472cfdf23560f1c23591b48be7084430e8be322f209c480180e306f90aae1e78498855308444728be100de05045f28cff139a274415491a10be217cc108915d232a17248c883c5004e00ac060813f1fb2034c66e42a9a7ba0aac15482711df61a942f892cf23593bee90e91b720064b3c06083cf004e0f149094be191ca084409e807b01962f9467f89cd13a22f848d085f10be633768bd8cdd21112f8609e89d1139a33fc06593dd055209c45f086a50be246b48518cdd828e4b3a5f0c13d19c2155c9ea48e58422337403788e527a2059c0ae90fd211206a40d18fd927b64312472c06f27ba2f84472933d02b204fc893802301824f625f0c5ef0d4a2f8477d8ef904e23fdc9f0c0c101263c4e04a865291cb0864022814100de1964789921d236e42bc35080df27c2146c0b38163224e41bc07c88e517c209c40d1900327b643c2472c0330dfe1c7c39f88db11aa230c47388a511ca17343b583cf032a0b9c9f4c05b02361f0c3d553e1a7d20a9c13893e0a7d3489c8578bdb27aa149c0d48bdd038e4aa266ec21100f633749efc55727a133769ee8cdd0bde2f841538b7499bb04f49ef8be119ba09c49ea855903920df29f3c8e711ca1daa9efc13d0dfe196438f93df054e09c49f0851b27cb1cfc9f1c8d511ce23943b453e1a7aa2dba9efc71f243a1a8409e8f130dfe2f6c9ef851b0ab21cfc46d88d3118623cc45288f126fa2f5c91793650af22fa29efcbdb215e4f5491381a90a4e4aa40e48bdca7bb45e43529170a7b7024406053d9a006069487853d78c3a341c9eb8d0b1a0217bc8d053d797ce0a9c5bd53d5a15e489c80184e9245e484c23583c6a7a7149c85253d1a342466439e917aa79f11dc23a838907894f36325824f049a1bec9e5c4d309aa00ba91ad10923a2162c8eb4a5f829e00dc52f485188b2165c25e478b8d02114c3c5923510a14f26073845b27894f1e37086e90ea94f1604a80c284c3198c0f38260a71f1cb434585b90c0e4e3a1c5c38b2783013c28853bf8cfe1c8c3c553bda2ee09c480053bb9fd609c48b45229a452454c2df91fea22340f40c390caa1eb1cb428986e30eb11d7e88885bf21e90e2e39685110a260e2c1e1475d8eba1b743af53b9971216ca9dbc4d525412e262a68b88a76b061c0c98f48a64f05740ad8758a543152c28a505f8d16100c23a505d8a96144274fd06703263e3a545c063003e07ca4f9d05f1f3a113482e49eda16e41ec0d78fbe93d3006c00e817c915f1a2c24f86c08aab1a2c25586c080bb01b4035803d0076019c03489d700ba1bbc30389e90aaa25fc545455580ba1bbc30389d71d3e1c5445782c1128226ec3338555048627b41978173121d27b63838c1a8aab01b4035806700d227a494f89ed13e61c8c33d85549d3f01744eb894113761bbc2f2897d0e0e16d433381e71d3d4a2e91b889493d30adc346824906c24a8414d405d807600f402e897f862e0bf202ec1e313ae01745459327253627a44af898912fe266c32f8707048a4ed24f4c1e3264e4a6c4eb805d15161c2c9458667276e25c44f48a5504824ed61ad93b4a76f078c4eb805d15164c9c945896303c64a6c9db803d03ce4522945d28b12c54e0e9c188e4a5174a6c02e928b276f268c1ad89dca64f275c02e8a8b264d4a2e02e928a95172a2c4bf834f12894ed63418e86a75b053496747a78f4e206a993c05d264d4a2e385893b128a4a2c4a8538d8dc613dc3ac532792fa0d5c38589a31376258c945cf510cbe306a02ec05d0e2a0b3c457405da51626ec4be89631282197c0f38241069e4e34130896300ba01ac00b820b007a4c9c1379128a71b1fdc41688ef24c54c9e01e9148a5170174035801704163d0c94552ff8b6a225440585c305de17941848756a5ab1c1c32f876aa51700f41b189dd00ba004c03380c1137625f44b189411382197c3838683069e09040f3872325161a2c4d680b91f894a2e1ab92ff25153d0e2dc8f42a5371ca4459528b8b6a22543f885c304c2179415286bc901f203c3fac8c30fe949668a1904b05d2469a921c039007e12c422451b987fa48f2858c68b094e11da7a8c24524b13d0e303872b11453c168118f59031a42ea777c68b094e1b02770c6870d793afe0f3912e9d5f) (q (ReplayFast.packedGroup 6 0x337c67e8be30cfe16dc91892a18caa19bc6578b77048213341fd9320a463146c66f867f0eee133446c83ab19821a543c885950aa504c64e582a919fa337c3938be31a120d7c9df88f911ee22640988d052526495c37e8cd1246233d2949ccfd0cfe16dc32a866f195e2ddc120924d87f622d2098cbe31a120d7c66f8cfd13960aa439385b70e26495c32a866f195e2ddc1fd9244825f04bc098879b0f3948c62f48e318a421cfa6bcc56713e332bc479d35119a123c638792fe8557011c15548e786b24932470c24311e1237e02493e091b316dc6bc48d7896e27c2468c3fb252509f6341827c919f1c9c9be48cd8ec64d9a463c04f246121462108850826b04d49db48c38dd64e32460c1951c6115062db854091731cb495048b78cf24b8a09cc04b0271227e1f792bc912f0db495345c18b6a170208dc033023517362db85cc83db00d40f641eb806a07aa0f4c03503d10e6601b8398872f00dc1cb439b806e0e6a053c031014d028e01880a2814b00c405240a9806202a2099c0430265047e019811e8177010405d4201808a0802101c045040507fe02281fe83df00d40f74205808a081208ec03302390ebe02383ae8763011c1d843ad808e0eb21d9c0470765173e2db85ce90bb239c42e489391ce225a404c8f31011219e479889e90af23cc43340119172004241ac8b910691f9e45c87e68f7322e43dc483d9172215a419c8b9107920b646888328f8b23443e247f7905a1fda3edc82d0fb51f5641687d490df224c43748639126218a423c893108d1f6644987d88fa7224c3e948b591864d7a455c8c31181226646c88d6901b2364406485f91b2217a41bc8d9113120ae4158836915320ac455487b905621ea42cc82b10b120fe415883e911322244544829911220a2403c889100d1fbe44487ee8fd322243f4483191c220c23cdc8df0f351fb646f87ec8db7233c36d48b1919a1b6a404c8c70db518d645b86348f6722d431a47b1916218d2166c8090599016e3d9805a8f571ec402d47a98f56016a3cec7a900b500463ce80108f3f1e7c008530d8ce616dc986537f86ba05e419586d9065a18cc369862d0f0a23d443fc8e710fe158a2e1c5b50b8517162da85c48f4719a43d1536d80924f1240ac04b10294a6e3b1929a91671d8c459535d80924dfa451c5b91145417e24f905e915f19b445752438cda490a0f1c76103c54d0e3b193428ef31d843bc53598ec64d7299fc69726d94cf63b19358a5a30134968532d81d602aa965c04f25954c0e025933ca58f1d8498152bf8d024c12959c765258d4a5e11592bea47700ec95945d78462175a091c03b02453f4e04580aa95171d8c94b420b809a082a106c04d0419083e026820e8427013410943c5809e0f121e4c04f07910f0e02783c28783013c1e043c7809e0f1a3cac7630f291e4e3b187928f2f1d8c3cb47918ec61e423ccc7630f310846026821083e300f40f8433f8eca0cfa057c039015d0e362dd838c825300ec094412580760492062c0490189032602480c88bc716e42f147f380761fca09dc04b027504fe025813e827b012c09e40c78092031a060c0490181030e02480c2815b00e405640b1807202c2093c03b024d04de0258136825700ec09545e18b7217822efc5b90bbd17762dc85dc83ef00f40fb41f3807a07ca0fac03d03e90e7601f839c874700fc1d143a1807e0e821d2c03f07490cde3b2833686731d9419c433b8eca0cea19ec76506791df63b0877c8eef1d843bb481b80924f22402c03d15151eb6026932c8be700fc91d42a99a0e33f45f182a90c6e206c2f985e5100a337c393867f18ee330405c83ab109d17ce40d933f0be63f4c4e3807b1a0a18f431b8be319be1eb42ac8ceb114a149c9138231261645cc13791e68be701c42f9861d23414cfe31d863717c61ca43c9930b86ae2ddc12088f119bb0d8c64d48f1869205e494c92388f5b15e49e787ad08dd17ce03885f2903733f45f18d09103623c447988e30caa33728b8c0710c3145b612e82591ec5337697b8cf4855333f468382a9073e3372436c24116ed213e66f875d0a36334426484eb10da230c4278be187fa115a1cfcbe319be33f434a83c719823f4c1d5807123224844108878f22da09bc8f142a999fa341c1cf82a917c233765f18d0906be337467a4fdb96ee498c6194cdd8cbe1c1c99c4be199be04f43b187290f2633748448be1035e431478bc36302fd33763b18cfd0e4e2f8c33f85b7099a2f8413885cf1142239c43f933f0aba06bc1fa90851ca2194c0ef821297c31d8c394879306ae0d8c64d8179267e239c3eb93b30371206e1af93be85530e7c67e8cdf17c6341c4e3813d1a0a0aa437f80710c2a206a452cd0519be15646758527233117467e98d0519be1d8c2e893e10ab233ac435c5271ff5206e393867f0b6e3c5c78a91a1215e4f84801827122f2173c109889f005a23cc1e288d3242613a439f45d18ec615e43c893cf0dd24f821cfcd07138e21ac40d85d122ba3ad475982112546084c0ef8071225e00b43298cdd080633d41cf85bf231d174639b8cdf1392271409e82270ba201c4065821122e2457c84283dd1fb5174611387370bca33f466f872717c619fc2db89c9138a04f45f08fd318ee34241af93bf11f2230c45285d1074e0f4c9858213004a0304239840325ea32ba985d171210a) (ReplayFast.packedGroup 6 0x4fae30a85e9245d4f8637f93dca7bf337c6828cd10aae148491253dd8cca35e49dfd2d70ed123ce2bc8d0906be4efc47a931711e54f461a5876b1df74e1c196478b939a021c23d8be319fa330405c878b1a124f3c800857719be0f1c77d53cf81ce031a1d4c3fd075248f24f8ce7b11052736203808708f62f8c67e8ceb139a27c49e793d727a14f6e3379256a7b333ac6828cd10ab614ac91253d78d2a4cf29e7cceb1a0a337c2ac8527244927c623d8be308c627c2991c52b0b194a0e07881ca93e333ac4f893d0a46306942c849f199d634142bd813d19be156429384cd1ff642942c681af111a4c5c2af49cd9a0a2f8c67e84c3198201c407380b9042218747ef8fd12006400439e85c91ff63fd427c8558880f021c23d8be319fa27342038d0906be4efc3c588f519824c5c24e89f0939b021c67e89cd24624b8c5f18d0906be4efc47d87a519d611ec9e75231810e2734675847b17c633f49918d070e264a0c9188580a5071cb42bd87591a12146c1af9283277d4f563d2858ca647021c4e68ceb08f62f8c67e932327a334241af93bf11f61e949e7d39d15954c8e043846117c61ca49858792939b33ac5f184c3198203c407380b9139a3f0a6bcc4cd109f0fec2ae478b86be1c8c05c83fd0f15101e0438be319fa1ca415884071982213634a85790f21101e66f872708f619fc05c83ab08aa2134972884f0b990ea64418e7b08a507f6122834b2645021e04381fd0e622f8c67e83a91a0a4f242bd8577198233ac6bc80b91a0e33d430a85e9243a400c23e80c7019203846578027080e19bc1d08442a7932f8c3c88695198202e480080c70192038c0118091224a04dc9ded0ef034642b26bcc3a91a0a1bfc67e871f03fa021c5f1867f0b6e33d430a865f0bd248bc2bd8cc101720ff48018769018e23ac07293911af222d2701c2dd09c10ea604381fd0e622f8c1588cd119d60ea4683871326fa1d6428d8619257a01c41188e030f22467c34a80c72779380e7018be2a78b02e47fe52a19f8606ac7d84e038af6172c660934b0172222c3ed858f06ae06ec1bd43a9810e07f41588cd10e622f8c3848cf50cbe1da4471934b0b961e4434a8cc1017240049538cd119d61c2467a865f0ed2238c9a585cb0e621e541d487151c0630ca2e5c57b25410ea6668870919ea197c3b488ed0f4a23ac4f387370e6233f44e289c90eae1d642f286190a36170410a82310b1e16341c980dd03824b3c76191b50a361c243b1867f0b6e27144e4857b2582330416080b9099646e41fe888311024d2c73d885f1196222c22b84e10b96163c1d4814b22ba457c11292cea71b08cc0fb537d8e261d5a99cc3fd0ab91f6e44387db159606fc0b881b8a56b137c8dbc85f1101380e1ab836319360d1470142b18e6215dc2a2879104fa43d434a83c3005604da154c109026d07f65f18d0906be33f49df88f911ee1ffc9c8889903fa3414158932119ea1c042f482a8855714ac09842a99a121c8c5f1835f0cfe27148db921d0b9e17348f7873f03f60dbc0aa82a9224e400c06e858b01720aaa158c1fd1a0a2f8c684835f19fa4efc47b889911f24e444f387230cfe27144e4861519ea1c042f487410e7e48742e691a1044a0f440aa80df0f56206440391df256a0ac417286630b854ade381852b0e7d4a868dc8cc0a527037c922c7ab100e0ac26bcc5cf04d646825f0c575198217ae1fe84efa47a334213ec5110a1e135409b41fd810e2f8c684835f19fa4efc47d87a511ea4c5c47c89e70e5a09f40fe92a11a0d0fe63338b7684fb3344396865504fa341c389866f19ea32bc38683950eae17942e0427d8caa1c2499c41fd8e261ddc3ac8d790a3633ac098c9cd0b1d04be38680b5872a1702043ccfd17c619fc09e813117c2341c04392311a0a4c8467a87010bd24f12043c13117c2341c0018cfd19be04f45f1867f1a120d7c9df88f911ee4e4444c80871a0a4c8494992570dfa4df2043cbe31a120d7c9df88f725f223e43ff82a519be1c9c09e867f0b6e27144e4871304fa495c0fe81fb0c6e18f432a866f19ea32bc5bb8241248a0aa413d808707ee0fe405a8cc108e64adc1d385e50bd61d74097851b09dd2f860988be12642341437f813d19fa2f8c33f938d0f5e4f166828cdf19fa48bc85793c5075613a466092270af215629e2ccfd19be1c9c90985cd078e4e442bc88db19d64ede293873ea7670914198538d8dfe33f466f813d17c619fc684835f277e23e447b939111324df63d7935ea6cf08cc0f9535f8e4e173439f84e9215d4c8611d861ca5ff06a489252e38e5231de34a879097c304c45f192a117c2330434a8c77257b08ec30c4be199fa337c393867f075602e45f0884f8bca213a953c0e5018d09f61af82a522d209f4842836f035243e2950cbe31a120d7c67e93bf22e723d43d09317273e3342436c241116911c60b88aca873f191423842a9854a02cc436827a8263272c1548cdf19fa2f8c33f85b72542272c15481312462341467e87af073d22968da873d244917461c183c4873f33f45f1867f073e330405c8be0873f272c1548131073e48c4682876119be2f8c9538579114a33ac2ac85271e06489c30e8071046217441389172a54f48bc9e78f0f0c3a01c446f439f93960e7a5f0ccfd19be0eac2db88cf114e4e645f052318e261ca43ac87570bca)))) (q (q (ReplayFast.packedGroup 6 0x33ac66f943919a12f861f283e70ea9172e67e8be119fa4fdc04380b71a0e172c6828ceb0b063344381909c8b9733442a4872d0e261d5467a870d0bca160c2e5888313ce2724098c6550cde17041ca8cae816f33f4098944119be02dc86e8cc0816f02dc67e42aba712161a098c2ab02625082a21c8df08e5478e467873f10ce234a155ccd10262341437f8ceb213a342467582ab19f942762958cfd0e3e021c03c8073213a172c184888123c64c2e44c85e50e7d04c6668944319fa33aca208cdf261604c468454438afe510667e8cd10e120fe43b488e3269648dc2e593811a1150fe96392b5a56a32baa1ec7a316ed50ee18482fea873133428e9437a4ae33d4337870d195e50ce1ca9212a837024406044ef8f422352043c08709de4fb2a0cc45f24214f26084935782b604da472d3d70e622392043c4ef19fa021c66f93571fb74b8c311d4191a11021e27780871fb6188c684520d995e33ac66084bb08fa486a7edc72d25c62396a038cc117c64f2405c806f018e4002277c087061233f4277941b1a0a1c7c4728d09270223dc44c8fda91cb33f46828be119be15e466083c7075650cc472920ca86b34249c0942991ea4c5c2f5541b89de33f4a148cdf2712506c684542383924a3a9c4c579114e3302277c08709de34249c486230b014e2667e938111ee226439183091a0a3f6e67a89c58e0217a43a046238e5a33f49c08317063630cc3118d070e263f6a311c8f50f422712277c62309de5082311c087063a13bc66f857f0c46341c2a994228c471ca434a8793099a33f43938623010d4cd6a0993888c470d5c18b83631866326c38583450586188a277cceb010e0c2467e84ef1a0a1c7c668909d8a561c0c2e5874311322202277c08719d613bc68387130e620c5c18d8c331fb742744e4c71324ad13be1848cfd09de341438f8cd10dfe14aca0988d50e8513be2bd8cc107fa2714471934b09dd271618b8fda914f19f42db87270756075c46785e5099a1ca405b8d070e261d5428d84eb19a221a4278d317237102de4e289c9016e33420ebc3fd099a22844539317273221bc2b18457035e13c205bc3ab0cfa0ff426687270b6e1c2491e8883110239ec9c892f91196115c22788cf266a13ac05c80b707ba08740eb85230f561fbc0ff543382d2155a123c29f0542091c1075431899a148491e942f89d64be44404807900e1eaaa16c161024d50ae1248336a50b0d74942937ea8471c4c04387290eaa4f7e11e8618a13b19bc657909d0c321d5284ec51b19a2132c38892b4914b024406447db8fb64e122fad12722361cf487f4087a13a021c0a0806f00ea33f44e289c9236a508c682861d245e229411485f502ce057489290ad034606a40d590ef200247b404880c1051609a48cf80db055f1eac40382aea6bf17a405ac66101694ad6a069213a56a4d428d5c8f5262e4d428b9c8a5245d42769ef808700ea33f484e85790aea342466f867b270223e447b93911132508c682861d19ea4d7c2f4815d11ca489a86ec5791a1245cc9c0509da7be021c037807519fa3304a118d050c3a50a466f83c7075646ac909873d241a059c0ae9115213a06a40d190dca85333f45f0c57717c23422a13d2d70ed55096333876aa8474f7c043854f056301d4158542199be13346758d050a4e5072098d38111f61e9409853dfa7be337c6758cd1099a507e28e941da7fa2b2a985c6950e521e4c94f930aa7fb06fc0b893fca6174c2c5f15413a62e1e849cf540d872a33d29fac1330f9a1e729efcceb19fa021c03a806f11e6341430e91e31a124e0447b889927be3342155d38111f61e9415553df8e3e14ac38187af0e7d478e8f1940727ae2f8c063936f1981478e398857b1516330467e8be30422031c05c8fd11fbe400c2e4873d1fea13e47fd48f380ea152c158c6190eb9021e67e808711e6478ca008d090562337c9ab93df0d324e0447a9317099a4fd41d38cd126a25032158d1e327da0ac48f1ccfd23c63424a09941ba832337a9afcd0519fa33d430a87010bd24d7aa0cd38111ea4c5ca0bc4711d5d50563378776a82733f48f18d0911e62f869c088f5262e2f828f1c8f3010e33f44e589c70af215dc66083c7027a337c1d5909d06ca50248f1837b036a06c40e490dd9fea4374a08c0910185503e2d1875ca81b32bca05c49d080611ba9ecc6970a831ca43c842b191e633f42db82b10e5a15146848cd10eba09f43ac8723099617941d386fd0e2a1c4c2a08c331a0e33d4450865f11261e849ec88c8a7eb1c9c47c93f511ed502615a82b300f54fd69c892f90a8213ac2f2851b0eb94f662e182df0ed523ce47993d9010e23cc67e940925c64fd2a04ccfd26ae4fd4a03c69726794d5e6608cfd19be0f1c9ab540186ca4fe634b879691e733ac4798cdf27f234142ac8527280150160bf940382f24392a00cd0519fa33d430a85e9244d4fe647993f9010d4ffe1618330a46706fc91953fd8abe4fee43e858ea7f34a7c2c041318a3a04c2479c8f319fa4fde2bd93f59a124e0447a931719a2132c9f9c4710abd4fc62e093ef89be218c44e53d18ad61dda479c8f30b052736332876891e73304675808719fa1e2c66f83c7075623cc68285590a4e4832479d29f010d1e2e3988a8a880f09149e84087810e2f8c67e8407139a1e2c24e8caf11e64fb66828cfd19ea) (q (ReplayFast.packedGroup 6 0x519e2f285dea8cb20949c2546384924acaa30c3510e161db2a2fc0b90d0a09eaa2ec13f2606042c19c545b9012238aa2cc8250ac149b638a926ca8af0ff405c868508a5515694c832a9a83057409e4c85a8aa32141a18d40a8ab0d441a58c44a8a708bc108545180e201d40e548cd8c6e18fc466544f8dba1b943c9944b8c8e0cda5ded44b06a20d345de544b990a0d4c5b0544582ca072c038831ea87f01bc262543782de0caaa1ac2cf060150760ac8136a81b0d943cc52f78f861ea2909c709139a4b5c9a8520d85860cba786c6990ca5337616786fa85bb217c44c88cb09c20b743a14cc187ba08a446ec30f092d21a638e944a88e3197c97b413181260322097c08d0155021e0988f0d025e23740438c331a125154682944f1a0e33444348caf0ace48aa097c12f1a0a04c478688dd010e30cc68484711a0e50546578cd110d31c74265870326a2220444288cb11f60b043c3835706ba0d7c64d942b17c511c604381311866342409784711a09215e2659444825f04bc42b8d0690bb059403d412f91ba021c42e869119a21caca0a8caf09964d44441888113ce4be40978755281a177428d8545074e484c66f86c709d521766608cd10e56505465791b90996220c4f3812f0eaa146ca1b4857810e23740988cdd1982507466f8cd11866342439286910e564ad42658cf50b6a197c42e8caf26a2215c441851b13ce483242ec9cb138e1274201846f074e217428d8759284616c242ec70909d621a442e87a1286950763958545077e1d6418e827c99bb33446198d0909961c248dc8883110222144f3885f11da483428d854519be1c9467a85b50cbe3374465520d8e564ad44e589c70eaa1d640979423251e32bc25985b091bb33ac90688dc833f1f4c0cf53f3877e11ba906d455283923760438131241a1a446758c331a1233449f98d050e0611c42958d07244a4f6c2a88caf077e1ccc1fd85dd0bca23729f9c13119a2021c90686910e564fcc68393db195e4d4444189e7025e4df43aa85dd02d20f941df8552825f04bc3308cf4a41b483466893db28a530ce397868f0f2104c60988c330dfa51442bc85751a12337c26694551a0a515c6838cd10a4250faa2bc4cd0e4a1bf4a0b54558e263344a29d3f31a0d5146619944f1a0e1c4c675941d9a0a334429584cb2839513e66893f3a7e633d27edc361285530ce0988fdb0af215d46848cdf18663342a26c4cd0e4a512e37f9417a4a21574312862b25de1da2619c4cd0e4a505c440888511f61e1c3c1835706ba0d7c3148c9b17c60924959942b18660b04a24c71111955116384941324a2157447a944491bb1c7439f88d511a6237498b92370f4a15843c381a70b1d11c638e86ff24a211c4984541f8a4e163a7edcfdb19a1493e446888b0f4248dc9274fdb99d6021c09886910996507c6848581077e1ccc2ee85e51fb6341438e852b0e061cfc46a88d3262e511e91b855d288b18ac3c14fdb826233aca0f8cf527e63f6c68353f38e1a132c32f876911c64d2c9f9541f899615eca0f8cde825f17940978cf4a88317943aa523382e248ca42bc3950cc21c3426484df10c2216c4f388570b8213aca1ec5e5074e17727edd3db195e021c39581310d2216049a883bf110617744f385e51fb633d2a1cc8850abd50d666e88c8a7ab179428d873ea7134b9c3b54cdd85821c24270876b022a0b849368c32914f0e0c1e045eba7aa23b21fcc16f080d04c6660808707fa229c66f85870e5e1a3c09883f91a0a50d404383f91a0a1c8437e939b099a1c5c2f58c33110233d42da88cb058633721fcc6fd07fa1c4c6688d07271233d2098c087114e161c347872f19be33041fe81311a0a0fe4a1acd0719a24c2e37f87212862148491e83a711024c2c2ee43f9826234144538cdf07f233d4a0a8caf19a250a638084cd0a4250caa0ac56728295086347872f07ca0fcc2ee53f7919622042ae53ed8d1e1cbc2f185dd0462187a098c087114e161c3978cdf099a0fe46608cf502623342311c7070c4504c61fe870d0262341c9c4c65f277e48f295ac54d0c1a1d52098c70d2372220c4f392b50eaa179409887770ace02d465752b58e1a146c2ca87770cde4ad2453c3f9198215dc6848681114e341438e94290f05229e1fc85771a12330445387131a0e4e2467a48a7914e0fe29c4c65f26354d260d190969fb704c492b48e580460322453c0870a8a1ccc67a8759062e30cc4538d07258e2b2c657943d19a1229e67a8c330e1e197c66083fd19a248f444293488fb70d949cd43f999820fe42c147af8462082a1fcc08727360fe467546238cbe4efa2e5c8ed0ed104c6386813087f30d5c1fe836506c62f8c64d80b90fb502de26e906c810f0fe466080b719fa021c66f8fdb27d9021e1fc8cc1016e021c31193ec87f333f41fc8d050b961ebc66f45cb816e33f4472943487f30ff467e83f919be13344538d0926324e021fcc5cb010e153405b80770e5a09f466883e70eaa1bf438a8713237230cc683888507f24d264768acb21bb0d443b5509d8e122732311c0770e5a15241da827c8b9733ac05b808700ee01cc56581cb26910aae1cb882b00b502de67e85cb19be02dc15585790c450aae2e58cdf19fa33041558d050f5f0eac33e87270b6e075c3d788ce855733f405b85cb0556337a05bc5cb2842172c05b8d070e26) (ReplayFast.packedGroup 6 0x1334a92561183e60c1c11b85deac1f0b541268336ac1b178c3d785dcac1742f47ad818d204958260b18122ab431c04ad056078e52574ab02c0f101e60de28c0cf7d227e096c8c0560381d603cc22156018a56564e38e95930b1d57fe071941aabfb1adc3588652abf70d8c9a155f98d860dc43ae55f7a51e01ec309875cabeb15c42d753f38806127c9f952eda5da234aaf9c1e722ad57c611a81f6abdf1ccc9e655ed8d0e181c35d53358a564cd2af5c6892ba557a633594aca8ef234c3a154178e4a1334a0b4d79a8ee35e2362d3a50d871b1431b86c2abcf19b425886ba919f16dc46755e58e261de2af1c76925ae4ce243ec87d264557862bc8796abbf1c8429393e4a463120c1fe86770cb21da447588e311da39ec9a587a508a648c42b055dd877e5314aeb85190bc6205411880290415478e33b85b70bde478aaedc15b0279219e43388e2abb323ac45586a6abaf0efc399850e92cf13044b355d58bf21cfa95cc08b0675480e2dc92b8816f480c05b9224aba70d8c3c955d191ee226439f55cfab3e170a401c0d7055a028c3da8802ab9b567c39f55cb8e82226445f55c9882e11ec35d55c78d124cf2ae2d3250fe1570e2bb8c32ab83544c3c255bf8af230caadec57925c556ee4f38882908f211c44e526b874a0fb493555b9846e07daadbc3ed074956d61d592bf11f239ec22755b387562362ad8c3fb082d56be33a865b09161a9a194c243065156b633794ac94f3090c53c558d8cea1c742fc958d0f0950ee47c88f713ce22642e1874103ca50eaad5c6ed05fd56a632c876eab37566c47c55a7859e49e417f81610249569644988bcaa5354a447b55a38bf2170cacf8740ab4317e42e0559f91262352acec34b0edd566e45586a8ab3305b498f55978cb21da2acac70b068a1daaac9d2670f05564632c870b0ed1563e2e4922ca79b1d949e6558da5f61a9aac5c7090ed15626309805d00f5561e25d84c501ce11e2ac2c0f10b4e072aac1c74d0e921beaac0c1072ad555fe09d957d821a042c37d557b81120384055557980525072abbc4dd01f2047aabac6370c8a110a224c4490c7a1102ab9c43d0852194aab8c00d073155be16a824d06791f2608d830b10321f22ab6c3cd07020474aac8396aad7057c09242018b920802ab4c15b045e0c7aab3c7ed03fe09a4060556581aa00c402180f90f521f0c02c4bf78c7e19442224183805200940c146ad8d661ab432940598326047202ac05900aa01445fb853888ef13741c08396873f0e7c23b55638b1648923dec39710561ef2ab0c0750ab1557e0378558aabb03b4261555b8c6e1914222555990561f2aaabc1670ab155560848814a5fb196497e555387a61302aa8c31306e5553e21184350ca5553611080350086051c9b9554b847a0fcc3a9861e91634e444585549821e1bea3f4c0f9023908ae115820a80a7015c029805903d21fa43e487bb2a8f046c00380a2aa8b040c09255438ea60c7aaa0c545027554fe07d818d023954f622e850b078154ee04580acaa73025c0be55378e621e4a05dc07f017554d604480e1018554ce36786d72a631e14a97d26106514bf697e8768aa5b08d40f85329807e4ca2a95c3db0b16037424c552991321d02a93c70d0e1e1c0463155258e42149c27555238c421e12a90c7432a3f2024469551d9cea1702a8dc3db1ded54663f487aaaa2f545c64487111b45545e381870518c95456122827a8ba30f842e85513913223da5d6c65f0cce2eb2a88c027015520761ac8245252a2074196550f8f12499c2c855098e5a5422a86c3532a17199c3b755098eca0b3c38a833d0c961beaa83c163025554160b3855300e6072aa81c2d70679540607480b0a9ff056409e4fc583ce3f12a7ec0e3018d53ee045817ca9f3038405854f78d061e127dec1af1f7953d638b82cf24ae53ce31f833ca9e30cfc16b813ea9df0d9c124932f0dda0cfaa76c353284b1c24a1254eb86720cec37686470f25528e33094a2a9d31ee43e354e784920cfaa72c3fb0835538e08c84e2a9bb4dcca6e47d1a6961f42a70c71d0f0d537e08884d7004e05f2a6ec8770a79536e3898754a9b31c943c354d7821204eaa6ac24128bd534e47d88ed0f121e1c31094d18d8e1da2a67c647067d53361229238a883146ca2054cb82f252e2a64c71d293152e64438885272623eca5c54c786864dfaa62c6910e660efc2ee54c387e6187aa60c1e70e1e170aa5fc179294952f60b8855ea9770d7c3c354b986ba1e24a5bc7870c5a1b4c19854b586be52d27a8c3451ea152d63418788a9671c243b648cd86c6513c4669256a9631c7c46554af81de072aa56c71724ad49a61ac824524d152ae1ac8245110e4e4c93454a982f20cbaa53c171294b132c2af54a3872a17129e6c2cf279a4acaa50c3fd0d0a115aa4fc3fb270952769888560a9374cec32954998ed24b9c3c35497a79a0cf2a4ac4cb10d1524e2a2947aa8971e543cb86ed2895524624e948f88064fce34893f2a91b18bc2ae548b82fe43baa44c7290f29521e0df90b8a81b1a5ca0654858cce1da2a41c36328e61e5aa40c683182d51fe3959474a8fb0d84a31547b8e5a51d286ec70b21b951e63949474a8ef1994a1354758e2a0c5c3ac54738c8e4acaa38c70b24a24c22a37c7330bbd51b61678338a8d722443c3486d8d0a21b2a34c24f0675))) (q (ReplayFast.packedGroup 6 0x3cc11d86b9057d5c6e07884c4ae330b44017422b83b208aab8bc68b08065c563368652ab631994ad853c382b24f0ab89c731116533763b28cdcae2319b4201905f2e1f0a14b86c0e511bd5c2e3899414ae131b8c37587589187144439688c30a1d5c1e1f183c2aabf1d8c34b87910dd2194a150c0732abd0a66150864705315c1633c827aae0716dc3399324ae0333142bc8ceeadff4994389871718695bf631f8776adf30b3c93647518c0e1d72220c751088106e6b7c81b8adf7038ca0856f98fb223ea90ac2b72741482e0748fd2a3c71c9c29091e29ff33fe490a844d24155bde34385dcadeb1bac371875491b30eac2f388d88fd3050c3f456f38a1604eab78d37310ee14faaa4c3c12d4a0f12088c1112a915bbe03f80cd01495bb601b83d526e536ee6dd8cfcadd7011c4b356e987c6117c1e056e788d654d270cc11d1c3214f2b72c83f00b55b8e2cc817f06c61602b2fc0ed2cbd5b8623180e701855b7e3db80a5081a0e72b6ec3f32db15b6e16c811eadb3059cb4c56d78b8e083ab0dd61b03895b5601180aaaa8705a4aa156d3841e4b442ee56d1831a5afab67c3e707895b3621c80acad9705a43a983f30aad5b2607480acac33586441d56c781d202aab62c38307c20e72b61c3eb0aa55b0606c841301495afe04080a4ad2b1cc42bd9694ad7b0f3c1d656bb847a01ea3e7c8190f9d5ae61f283c0ad6f08dc95556b5847a0df2b59c6950f2d5ac61f785a70ab15abe0819678aaa7011caa956ad8026006c03d56a7ad4e049217dc10702490bde17d82f70df55aae03780730ab55aa61f780f109795a9e9628106ad4b1a442ef56a3811a023c329569b89fa5a6ab50c3ef02ba13f42a9569f87da0e82b35c0332cd55a76019814f07b659aab4dc15d29ad5a6601c80e900f5116e22d84650ca55a5e1e68381075a0e5c418883aad2b1a543cc56938dfe1daa9ebc57b27ad5a461c383a2850b0a141478652ad1f03ec174811aad1b096c053568b87da187ab44c59903955a1e0ae84fd02755a1602296838f562064185568180ee049ab3fc02d03e559f608e8e190a710436283810d027559ee234936cacf3058c092528980e64a22b3bc46b282159d61f0846b114d4a36079928cace70a24106802501893c7e01b83d726e523064608f1f03163c9a72dce5b032e062c6f24e4f89d2393a983c091260d59c6730858b1cbd3ade2c58ebc9c4f389c73f8eb705d638aab37c0cf1c25588e26e96229dbb17bc6c640a9882603640544ed985ce053408d4e8f9156220a6afc5e71abd31c62dc8c7118ea17bc6394e7d9db23b741ea8ef6931b39f44c68e8eacdb054c0a58e36acd74dcc3e3811cacd3038404480c09cb7396c0c48dee86234dcc39e88170621599e04080a2accb16f49b3566387d60e82641c1570202049263ecc8318f9389eb318e2f05ca389ab31c2e705d23a02b30c0e70112597e21980ac9cfb088c10e8e7c9d0b00dc01a8e849db30f741ec8ed8acbb59740ca818b1c45597671781871cb5596e06a80dd1bed551e26087a90f6e1f0caa3565988720e8ab2bd62d1bde064c717562d832a58b2b2ac01b00be02b2b29c2f92c8d594677b858b1e01593e04480c4ac5b065c6f04eff87ca58b277acef50b163bfab26ce370b1638d2b25c18701f6297ab13d6271e29563632b958cac4f16e4b13432b82be04aa0cec32b033a1f4e3e988229b2f36442f38d96ac7f040c0945627ac4e58fcb24c5ef0bf22c92641c5e71905591e2de8ee89b7717a42f78dba90174a1c4055645804602b2722c04700863912922c0db2489590e0118126ac833c54781873d1d8558fe2dc8b2d0bd22c9ab1ec5b90b7a083ab1dc5bd2c7308dc0f95637a36e13829f8c661072a4fc2b1acedf09ba3c0ab19c4632a6958c62dd83a0ac5f22243d5562d8b7216ec27c83c492132424486807a920b2414483807aac573c0c77c858b1cf158a621583e90739587e01d961eac4f16e459acb29166a179c597562582c204aab11c5b9161e2c342f38b0aac4337ec0c98e38900f083c14d42ad900e0ab24f5c6e90dc20fc44f54be18dd21b845f04ee9846a07ca725cee91dfe13a4725561f8206022c983561d80ee01d430c5611910e4e4c195556987fa1582966c3f10d723fce07984c29c3f19d438e87848bb3010c2ec8fb0946b4b3429c4a2b8c6e18fc14f483387a20e0426e83b10a7a20cc43b4a1f85d2262e0938fa08a030574280883587ca155a3a8c383074117660238ff52c3a17622edc83510ed17662ec8077027917663a88ffb008e3fd40228fd10bae400c09f85db008e3fd4015802902020f147d085d913160e847f984dd1456287c39e85bf1fbe0bec7e5498b808a3f44ab48fdf0e7a28ac26e83a11fe517660238ff5008a3f442ec86dd0e2a17ccb088ff31f9613742df8a1e8ea3011c7fa80451fa2175c80185db02ba0f9409d855702021c542f987511f423fcc7ef83071f960ba42df898a8bb701147e880471fea387c70e8a3502ba14041f2813b005655f42ed83c4946b28d40238ff52c3b142c800561b8fba58663e1811a946b01147e880471fea28d42ed8e1d1c3e293eabe813e946b3fec0228fd1008e3fd42e88ff32c324a8c2eb8fcb200616fc50f8a350a42293ab0cc5d72c32056c3ae56198276175c01496178eba5856117820eac2704040ab813aaa4b) (q (ReplayFast.packedGroup 6 0x60fe1f38510ae235c44457583d9ff606a4852583ba24241ac0c98f90b0734efc8dc481d82de2072be4c66d093e5f22412c825294960de0608472b06b05b4a5258339fce424c0d4910ab063127cc17c403088560b61f483a4b05705e4bde53fba7f6529243ec48310fa46e2c14c8832371609e1b3942ab04b1a3c2ee582387d60e92447c8ab111d608629587032fca17e4a1989e70da2236c39f581f82f25eba747c65b1d1e4d42a19c703072a4fbcbf25353899650ca747ce8f26a55f3e26497ceb03b217c26f54b18b6e52c239cc85f0e1216d405a839511961ce426f581baaf611cac0cd6a3015d5f56471934b2f7a132c474885f11d62114bea94e4b02f0f7cb7857c7af8e0cbabe9c70909925f4ac0ac077097d604e2df8398aa83153caa058118232266ac07c69908e960365db85e71775602e39585dcb013053427058078a361382c02c6851169600e39f84d92b4160060c384e0afff013402785e29bb319cc6ec57fd834a1574319827a9a7b34f424a57fb8ce617bc38f85ceaff3504414f57f781f6046abfac033006e138abf9c855105a0e62be9c5b72fa55fc60379644afdf041c09457b58e1a196cbda80b4afdb0e5438685b507f6196c4f38845116a02d434e8416908f211ca7257eb90be138abf4c5b70cfa22d2bf3c173220620941964e318e0638c2bf2c3952b41440e0b997bca083440c0c99040afc7008c09257e18d3211ba718c7211c615f7e03b80750c3d5f76bde87d103415f6e32b85f90d4d5f6633b85f90cae0e5423f97d7ab425696ad286a6ae8b5d14bde57d5831a138abe9c727119509e63ff88ab04f21aa4a33c1f928cd1ec641b87b0afa31a3c39785deaf9f14842704a2d945a517abe6c881110e232c9c986310661075e1d581d7119d5f2e45d87f92a294b7e1fd92de830b009c0c257c9880611120c2c02b03095ede1ca97b6af8f1b5c45a4265814219a413252dfa5be5ef2be2d45f2f7e4c5c3fd57c38cd222d2be0c1612a895efe26583fd0ac54d4e33b93529bb317bc3544dcf84920cea6e2cdd91b8a17a46e7443b8bf2374a213c4270876194aa73c36729cd171638683950b8a5ef626597baab47195cad157bb87f6158abdcd6a301595ede32b85f92b425ed6ad286a88b8b56ec2e257b381d602c2bd8c6370c8a10fa1c2c38507455ebe38686570bf2132c1ca83fb0b8256ec2b156fdadfa0cf2bd6c6790d515eae39585dea61f009c98757a9805604a2bd3d6a326595e9602d885909295e8e0b18126a443148491057a181da3f4abcfc5e71bad5e7614d82990d325042a21c6470c961944a21579b82ba04eabccc5ef1b855e5e2658562a6bb0a6c9ae82a29193132c46451e38e06478a8cbd197206613748c557958cda1a2c201905f08de55ec2f984428c6b0fec31a88b52726220c4685319a60a133498c57938e2e53d4bb1978aaf235da41ab945906595e3e7bf90d52f1b022c057578b859e5e2c08192792a5a0c02bc5c2cf2b4e07c403a8235024a0c02bc4d14904be3e12ad5c6dd2b555e1e4f388ab0b8609643545785914a0324049833caf07576c09e81570601501e2bb9406af032c446a880a117515dfe38e8cd2aefb0a94361577b8cbe1c1c2e144ad896612b2bbcc17126115ddebb1956eaeeb17e4a948e1eaee71c043838da0aee319ac45986dd24ad566e33a86571c3e17e4acd576f9a5605cc587576d8cd62e9abb5c24104c15da639487928acb05e43c487870c5a18ac3688564aecf0f9c1e05765a4c64b9ca5a41b98d0602e40dc8784aec70094014817caec31df493286370dba1e4aae2c2a70482571413255cbab961aa27adc0a1069a3d6a95cc0af011a4ae2bafc3fb18995d761a78241054e498cbadc2610fef1fdc4775389a7121e124cbc4b7132d5656aca93871ea150de1618343286d0ca6161834106513b762fc8edcab131844ac454978eca525a70cc14f1c311f260a687c8aa57054ca9554318e4250c296dc3fb25b514de1e885369067053c4195565828a5592adac6812b6954ce3149532a8671c34a1948f380ee23caba6c68f2e995cd611d9734ae3f0fa4b8f53c380964f0ab47c14d2d1d5a3606b968cace70394b39405982960162ac2c15f2b0911de1e88476aaef0524abb4201843a080295ac72b2569271638f89c4aeb30fac2ab5757846e5ce2baac463279d5ac60b396b0ad43166cb50568b846e5a2aaa1c23d2a855d4e1f6839cad53169cb5455a18cae5682467c67d119d54f61f1953c8177033405d5751846607c209ac72d02695cde0709736ae9f057caa245d980821762b27c0e12c9d229e1f596308c770f8445341e38c76078a965c3e125954a5e01e9296ae9b1cbcb06571985a65c62b3ec14f2cf95d2e3949358ae9305cc2b05747910a1582ba2c825065d5d0e9888784ae8310cc36053a787e6156a2edc239274d14ee11d861e8a6f05241c084e90736176c29e40578a6e015c29d573f87b6037c3ce573d81da02c2b9dc3ef0aad5ce61f6861aae6f0224a9a8699018107ae02181490981073e10e85bf039e07aab9ac6b5057d0a5612582951e255cce073846328215cc631e8474ae5f1a64239572d82aa1302b95c0eb1fa55ca6072941aae4f191c3288478ae4b1ed4b77572381da10cca9d572180420e82b8fc03f01da10bc03d802107394a3611d928c812f026404b8652ae3b) (ReplayFast.packedGroup 6 0x530633194c0a8771c04a1d42dd8e0a0b72b42c0352d09642e2f285e90bba3742c84c0710c3d226e33194c103ce226ac83c66d0d7964160a5966ab20717a46e3590186860d1c5b24e9f9d3e4472c7fc6dd26b10ee63998687298a1af435d85dd057a0ee425e4f518f2a1e5c36e863724ad28b61228a2d1ea129e61228a78b04b1cbcc1258fd89621114224955b080a5a7caf348cb89621b02318c881110e232c9c98631065d63ee24f846e86630d5c19858ef80ee63bac7cc1df042563de1a28a7ab1eb08cc1be58f38e2e5052c78c5b90d0e5e9c35f58e9a62e49f2acfc71724c9496ec7484708f4f1e9c92d535f8bd24d7cacf92b6b1d317a4c7458ef80de12fac76c67709061a9ac75d1b91af95d16121974488ab1a3c2ef982503f20e9c13f845527322002c74c4ef256d639e41587cb0235547e2da951f2ba9571e2bb95c6afb719dc24197dab18f1cccc6358e58d1611cac71c48b0cb61aaac70c6750d4d637e32f9498aa47235446987a1246e548aa4dc68b2935636e2da866131b563763228446b1b71a0c12288b4abab1c04aea57878e025e1ac6cc347155d46ae8d58784b0936124c6258d78e0219842e1574987fa5d22c6ad49d3189634e2ba85a8b1a363445b08343151d63461a08347156515969bf92610ac962ee25898bab19f17bc46758cd8cd63bbac65c48b2b195f36be68562b19305ccbdd58c7877e1462c4fc68b313d63163408784b18762f41be58c1b17205a42d6419f833e208ac5fc34317a162f6038806f063d62ee3369360b17316b4b9d85aeb16f06447ac573f8d521a9cb9f873ea5930df49648376b14712c4361588b8c121ccc34383b90bb9620e25885aeb0cf0adc1b454918aea5242a6ac2a729a90c8ec338ac5316230b408c832319e2233464a81730686622a191c4cb06460d5c38e862f192a0d845ee868302e2620ac33c32331460d8c64a836517ba091467783570e062b1477dc34b30ce05bc77d58b581725282c59c1952f9d600e44c87030b6a600a7bcc0a11ef1202e201880ab1631c5ca56927b24c962be0b890eab15b045417e5803b006232a178c11906860bc2c55c68b2e2162a6085813eab9b1c0c1ca95ccb06b191414e57d78bf25f5abc3c5f92f0d0c8e191983519de2b14c4b8c2d023262646168ac516e20d34825584782e2611c3c158a1a9da61b60b89860b06b62843819835185a2b1408c946111d2217cbe78cd92d2a1cc465d88b330da33aac1ac3230e060b3c5b88339306a5212be7c7032f9d60d6471934b3069629e03782beab4f0b3c18281032b4d516e2da945b08e15b9608c906699d305940e5432386463254b728cf1273633a438f8ac50c5e30b4a56927b2ec162960b9855eb08b1484a1956e5992a61146758ac502e6529444288fb31215af6b7296bcb08b3254191866b295a62946168ce90e3e6112c52d39b19e20c8c33594ad192a1c7461698458c5e2b12be9c8392d7950f61fb86a7287a113a191c703308a3254c518cef064633ac32c876911c64d2ca5f43238e064d0c9cd9713064633a2a18c3fd28610c8e66c84cb0afe0d640bc8bdd0abe0adc44088af2fa632a41918d78b14733bcc50d49519e1627e24f936ab13b1bbc14c8231048d4e261a79388b1370fc425e58038e0617e4c0155cd8bf25734ad05899ac7e04a416b8338b12f4acc31f94acb12b090cbe1c3f72f85612e340984b0f094d7e381935eb12717bc2e658918e3a4d92c41d8830f094c1675793112609623e33a9304a91b1e0c47b948d11e95e5624f9794af8f0d1c121865d2f8d62362dc86151e29622e825963f21a9622604596c8b10f58941958376a0871484821480b8d16127cc0d85f3087d0bce161824303ce0cbc40582f2883b02841ca866308395df61ae8328883b279c42287f5016a107413285e508f65df2c42c1e7069a40929b0c2b726c11f4e3e981a0aa630d6c34182452a6161ee2fc86570e3a1c0c47c88f730f6279c44c82db8b860b6c3a05883a622157ac40c8fb297561fe34187e0b0fb13848db855cb0f717e42da871d0e0623e447b89e71132600c46558798cd61df2c3bd28711296016b86847291df1a141fb93248db705e491c88232726221447786daaf2f0ff4c024a118f261e5434a857e8db71dac31297968c5f132c08c8703058605cc1a186db0ac618cc3178a11065d61d62659852aa47548c3b458738d021e0a9ead4c527aa575ac38c5e9298161be1ad94f6b0db1964c1c586b91c661a69a591b89b7317e46dc46db85861c0c4408887110a217c406939309c20bc4197873b0c621b6ac33c34b0ed96196390852109924be444c84eb287a38c2a18c3ab2861618e0bc92991b79618696b94a4b0bf195c45a5673845a59cac2ec3592b29533607180c29b7b0d64a664d559aaa35dc23f8dbcb0b7475c8ef873d234d616639886faa74719ac3bb5387a70e4e8ac2bc3e908dd615601e803b06094c4e1df87330d2258323f0d31326a11e6e70f928b2fc90b2616582c90f361f840f4585382f252e42af55c98cc20e541fd86890cd64d4444189e7108a572405a5851ab6e0e941f486baab931794ae4584f910a4d42beac3952fa96136835922309ba4802c25d3112371523646593172919606e24f981b2f9161269889338aa6718c4a995847a6225292c22c56d23d5610e346934cb083475c8e684dd2095))))) (q (q (q (ReplayFast.packedGroup 6 0x226447589e70cbe4adc2e0977b0e8e1b441c9822109c255c400287c8a843487ca1083a50ab647fc0ae816902c60e4c85391b120ce010c07c996d27d1574e38b973f0dba4b546b3868f2ba6359ab9fd2d52e7e65e45cd871715ee15c41a98171219d65ee2fc8679054e4bf2cbcc16d2e7e0e6431192d5294a354ab9fc3990cbe377437e868f32f20d8c238973f3072238c9a594a502e22b9cb4a8aeab2f30e64372836308e2238c9a5997702da0ce2cbbc55f0ac213341fe8d4d2d2a352aa0fc1bf283d65d6330997381426442cb8d96d061539d673a909cb2df1a2c237596d8bfe0884bbd596b8bf23672cb4c653025e110acb3c7171a0d511e9a59446b0e746e49889872b2cb1c5c65959578a560c8aa4cc9e701694dfe331886ca5ab4b549bf88f5262e529438b949902e22b3a9bfd37f2932377438e87170f061a0ca3e8be6a6ff52649bf9956b2c71a1caf347c58aea1f12a4ccddd292a4b529bfc35d26fe53846ee537fa93223d492f937ea6e305440e293710615526638b9499159e637e1a38b7ab1b70fdcc6d549986ba377438e86fd31be0e6296ac3991bba1c74cac949925aa0d2c56059618f4211c2a4cd499170652646488ddd32b20e6438e834925ab4b54471923732bf0d743c34c038cea1a0c6015499b2b2377438e83990dfa197ca4c835f28fa2f62caed47d1531656e38e98912a265752cacc71719a9655e38b8c9eb0cb1d0c2fe85ff2ae13776c3283991bba655ccac847111c64d2c0b99308b2b31c5464e871530ca37741cc847111c648dca5a947d17c9655e38a8accb2ab4b9c3c454438cbe562a196c35906591076a76841d11d545fec5d84b10cda1b8436f868b2e2e22bc15e94430be65e9cc185163a2fe3f84138916284ab18cc12a441d86a610729c5c7890f0e18b49c559538bc6186aca8c2452f2d653ea1391b8b28f0d2c94e59458c361b0ab17c8f92969138e265839509c53de61ca8f789ccb399489b441b87f6132c33083950b6a64ec9a89353110622044f38845116a217c05a841b082e19ec271822307ba03640a7962e908f0e5442394a290eb195c1ca83fb26a2122c43a593f8e4a215ac73c6750f1137766ee871519a53776c328ddd07321c5423888e32696132c2af817931ce0d8c64e58e7873211c4471934b0996157c0bc816d294e1c54372833915c1075e39381d6b0cb1c5c38a8d0ab0c364fc9a857f381e612fa6eec7151b461c5c6ee8b3d31422f02741ce8301695f4e2da979711d611c29c3d4ed02de4e1a1ccc71519ee0e646665529a6964a1c47353d58dba2a2a6bac36511651f1637e86e327a90e66ca287c519f60e646194bad87ce08dc30f439987320c8c67d85790aee1f1434795290dfa132cb9f8d75175a578ab9fc6fd0dba4c2cc32862511d21da29cfc6592b150e66265852b2a520b6437e9335273e23a4471885f269613841cc818729494e7ea94852b266a132c37e94b3273e220442f84e1032a2b1a1ccc4cb28264e7ca5293510aba223447483ff0b1a217c26f84e107aa03ec0a598e70731577634895dca9435ef496b909ca8631ad43294867910639eca5041fb8cfe1c7c2db84cb0cb217bc43399410ed24bf49f1804503f614c447588e904d64e444559797116a217c44c85cd0d4e0ffcbfa97d32e7d1396019803709c9370ec30958a8f8b1f14a949431292a370aa18c71f10ae33ea3e2c6dd0f8a0c8c42697f30f2215dca1857f3afe61f1419185770dba2134a1857f38e2a1a2430a8cf519e617bc91755718b1e16340a880dd2d051f16ab887c5328e0914a9486fd0dba33d445983571df62b1aab8c52b2a521bf4ca08cf28f8b1f1499a9528904f0d8c95986470f311f16265852b2a520b6437e86e52426504c446932301ba4ff40e087c511c65fcc9a59941294a32640b6836306711f1690984cb296652149cf83551102209c42f87c5105a138426f811b07aa55c2bf9c4cb11d2238c42f934b09be4ce491e83d5092e0ffcbf9594d875662d2ca3d94717bd652e1b1944eb28f651cca28cfb0dba652634b8792a86333cc65e943119b5651eca2836519f56516a4a9528b2871a3415b86beb2831c7c32c85ef27c9219e32c97fb10ce1da2c9fc9f128ad5d0eba18eaeaa531c5c67c4d9d8e3a54a4c484d959b1e36742f48d949b2f3b746cb4dc98bde179c6e442b180ee0ac212ac255083558beb178604b0f761ecc48593da62e529ac9dd3512b76528ac9cc62b247964de34a846eb26b11bcc99c3e507894efe33286d10d8e4efc427546ba5ea534c3c388850da2213a918c70b2461172e448930928d61e2444286c70c42172ac98c25d1f2164be0bf90eaad770fc4b5d592d82fe62ba98cc3fb26314b6e33480a125b564ae38e8782afd75fac44059298bca5302b1bd1b90232132cb1b592791c648dc9b259258f12504c47a59238e3a1f82c90c39524090ed61da839eb23f480c140c22d03be0a0410553e38e0619649f18e30b23b04f409b872d2af91dde3898776b237466481b84dd231d6466889911b09ba408ac8bc15f0245645616b833eb2271f1c08f5911816a0e5442340af815e5e34127833cb21f008c037812691370d3444d4f0d84923c32c86d77b1cea11c2465c66d119515961ae8564b0e3198cc3858438eca610ac09c3d93025528e38694a2b06319b4c1840b58e1a02d2bb9c70d2ee5) (ReplayFast.packedGroup 6 0xff4243808d1042220c187408d838202e434283fd06b209142da87ff1cf66544046945f04fe515c32b82190902491226cd3d50021121e0bc83fd252a1f5c98b925f061f158c36c93b2859b11c447687a511d2226432f87212bbe149cc3241d397fa15ec5fc41bdb296004600892d519ad066ecb088bc82ef1c849db41178172219c8dc40ff87ce0f0a046c5b526fd004607f92d51bba0e642da871705b21bf404680111bb629d45388657022e14bc298819b0cee0ff48dc888313ce22ac45a85c30d521a9c0bb821f090d066e38b801125aa377408b85211b6e14c4297851b059a16241cc808d1bb6195c5388a7501fe1bf437186dd1afe15d4aeb850f1bae0e9c38f86730b9a22849729391112622fc46d97e50b861aa435389c50442037cbd24117859a162496a80110e2e132c5388a75011a376c07f8ddd07320b6437e8b3f02e250cc6b381d31afe066c08b88db1c6257546db871f2922375a08bc6570b6a279c2e085c30726045a0cdc4cb0c5619cc2b18dd71102524444c8e311b6d045e455817109961aa4353821f01be125442a88530fca13043da8177037a045c45a84e108022194b4687d50335074e265865714e229d42da82d90cee0ff48dc830f110622043a389e7115622d442f85c10b861aa4353817703a60e4c1108487890e5462187c4f111a90b3696a80110e2e23720bac65731da120c45f88c5106e22643d285c10b861d1c2c98393044207040e1968280230e64238808d02ea238c9a5993930d600420bbc21f04a607440f440119bba004436880ff11d2226442f88eb1156279c96a839905b21bf40e989df0cbe1aa435380df2ef6087c2e08393006a17742608855092a14ac0bb874683a714c4c04874682ef197c35486a701be5dec10f830f0b81004600887390732197c07f86fd11d6279c2e083932ef600d46ee88e9113238c445588e30bba4b5439f8741256e655c298996d03a605dc97e86a701be61a424a82cd10aa28fc260430fadda205ccb842cd892a0b3442a949114c61302166c49514260c3a0e9cddd11d2226437e80ff0e7e655c0088e3111c64d2c04692d51b6637443e298ea82ef023407f86fd0022377447488990e7e655c39c8e3125aa05d433b8cc719ca52446814175a5aa3422008c3990cbe03fc37e88eb13ce17041c8977b006a3774474889911c64d2c04692d505b21c7c39f84d928b6074c2e7862b0ce629ac2b1817702f205d400882cc8b9f1bf41cc8ddd11d2226407f88eb13ce197c38f85c10e7e14c428d871506460e4c71888e3269622ac9c8808d25aa1b8c36e85cd074e173c3538db30a1e15d4c7545cf9bba1c7c07f88eb2722173c47488990dfa0e644f389c532da5dec96a82d92d0a037c97e8d088e730e6432f80ff0dfa23ac4f385c107265dec474889911564e442ee808d25aa377416c8d650662358c38f8673261a271439f86a90d4e085c29880df2d091c5638f925a811b1ce404687148e73023407f92d507321c5c6b380b5112a4d2cbde8171167d0ae605a89e711b614ac95b86d127e1023653086510cda03fc1cc87170dfa1ce46be84b10572366c1c7843f011a110a15cd2d50e2e0ae46bf4d9b8cbe54742384d7d8b0627962b6922a8e732984328864713ca127c33686e10dbe1ce436085f3300927963368717101662ec2b648dd899635f46ee42b9a5aa1c5c1cc88dd0cda12c432386c10ca208fcc1484b10cda03fc96a83990b6a1c5c37e89e72f2e1704610838f05722792530d2d507321b9437086df2e2e29846cd847111c64d2ca52816d02f20cf46924d9b87322984c35847094c31c5c96a86e10dbe5c5c6bf91b911060ff437e83991bba03fc53085b5317630849bf8bc294c30c8ccab8d9b099629826cdd9570646197cac588eb11d2279c42f88992ef64adc3a381e50da20c24c5684e09afb0c8ccab8a61a7fa2cfa46ec66317850236323866d011a4cb4ba047398dc21b7cb8b9831115e023499641fd87fa1a140fe47158732197c07f92d50dfa32d45688e8306a62df22eece75016903fe37e83991bba4b5438a85dd01fe0cc490983fb08e2238c9a588dc81ff17fc2f485fd05b2358c5318a611b360e54265865f213a528447588e92faa279c422885f0e7256c4a7284e309be03fc06c814f27d135ee1ac83f8883b090420e48dd8ac205c458a46238ca210fa2eec3990e2a197c6ee85e90bf2179496a85b50dba188c2ee8cfd1b3e36fca2188eb11d2238c97c934b237235ec6be990b298a0e9ca928db28bbb0e646ee85e925aa340c36e85e50d0e17742f983990e2a197c96a86df19ae562c471934b2372237466346238bca188ccb192d51bba0e642fc8d089af71a443498d7d183e0ff44368bbe93cb1b8436f99688c471c541cc8ddd0bd24b546cd862313ca46e46bd49e5873237742f492d50bf245fc6e848dd8cda127cc7898308e2b4b5438b8d0e89df13bcb494331a5aa32d46ee8331194a0c8ccb295d307321b7423888e3269646e4a5f884d1a210cc6cb295d307321c54689847102f2238c9a592870abe4e14cbb86d90c660cc238ac6fd32ca37742958399288623a442f84e511da1e94471934b11d6279c2c495d30e2a1c5c16c858f0b1a06fc0e181c10ad2508400285e50bfa17e42ff982513ca2374225857f09f2488a4f2d4bf13c90016295944311d2217c27288ed0f4a)) (q (ReplayFast.packedGroup 6 0x267e4cf82ef13e94dfe0759377ad5a02aa15cc70d05714dae11d85fc94df16e45378bb6a61b31fc9868c8a98ff31fc9afc34f0692312a99ac5b9047a5ce2763c6410c721b026f7cdef1d8e104c7654e41ac6a38f2277c4ef0e8138267208e09035239525ddc6e90dc21d624f7c34f13dd29be5e085e91775299653285e914dd3736bcf8dcca6470a9c610530d9b9a079c5e14c818b723202983c0350442259a745c2e91d154be633c86731839320663c85e719014b567498eb304b6380294ac5b922e301cc8b84dd58b723752948c5b93019375694885f90bce3752948c5b92f32372a92dc6a51d65203e2de975085df0b0c387824303ce098440782ee9db73a342df8edaa48f001c02c52458bd2623291cc75907e64af2906c109260d474e1f98618a27b0b9c174913ca38f0fbc2614d8b9b1633b28bfd811126d41361f885fc9ee72cf464481191b453d962a294da9b4b322c59f81191b493a1e31f86470d793a0e0029855279939d62bb87949b170c8c6c54e318e3a61ca6eec3ef132e156a6ebc3ef275136fe32c931a9b6f0c8c6764db3a242488c2c592189b3f46548a7825b1f15366e31b9730943301a4033803b007a01b449b899b275649bc517499586462862499c933069a26526bec71d0e06655ca2394769af7655c3a14d758cca1bfc2f795d91399359e308861300f535968908193031241acaa290ea9ac70eac9074d618dfe6502694d21b242211348004cbf8d16013c024840326ed306e1fb95b497ff3e2c871818d20c12fe6340992a975b179c64c4ba58d1e1cbcbff4a7587ca0fbc2374a718c0e602a535c3510b81298e01e96b694c300ac1e04a3f9eca3dcc509c22f0415277e38f935e8a33012c027851883730d7c0dc49c589d242b24dac35f17c926c608c906c91bb46fc7c081992099067e1a380a1033e49c246dc4310ca523168e3904509ba474a449c1712ad1173e34185ce90cf4d2c923486584720afa42ac6672711214e33383530ed5115e1fe937513e2115a41ec1931eed209e060941b28d11f5e0d28fe88fa7100cc0747c5858604643e9832e83030d940c0479986825bfa3a3c4cb28911ce61a1817324191c5e2da985e8e2b306c197432d848a0cb22fec5b90c3517764f394c08b9f3a1c2e786cd2a5d173e3c286c71d0d170632c876a8b270d243338243104623b40b9876b0d9a0cba1c4c5e30bbe0e24bb3457b845e4d8a278c6592b2913ae11e831e89bf0014115820b045e0bfa26cc23703e1125e16a824d067d0ebe385834d29da0464474880d05e90e6684881a91fc90e469a592370ac2157c31583318da21e12166d76303e907ee094963f2a0506f633290dc8337022c017417587fa635207ec005059e6154af7408da52e178c5d685de802319e432c876911d61ffc15388b728ce4bf2002c2d90dfa0e646ee800503361c8426485210022197c238945b11d623a447189e710be4be444c934b059a137c27087430e7e0e4407e814d0bd246e426484eb294a0ebc0b89618802337740cd80050a421c8437e80110e7e235492f93170e2e06f427888e7193d00461cc8ddd0bd217e42f2819b000a139c00886dd28520234cb38689313e579c2bf8790811b1c5c1988d60800b0e646ee819b03f60c8c046944311c64d2c47482d90dfa46e4002408d9bba066c0fd8323092e0e6438b817509b233144ea89d9011914c620198fa89b314c49eb801082eb37740cd81fb064614c400883990e2e0b6437e86dd193e27644ea95eb104e341c2bd817483f714c424b801107321c5c36e95c70aee209c0fd84d91a0d07ee00885310aee30cc36e884d2b8e125c0cd8ddd07321bf432f80870b2609140fd97d3197d164e6ee819b092e14c400895c70dba15dc4138c33010e1bf40fd8c988a6314c436e80112bd6164a298c3990a62197c24b86fd192635ec561459399be14c424b8ddd07321bf4cbd8b6e8a631c5c671452f9fbe422c0d490fe89b3195c9eb85b5193e0c3c662449789b22f6c008819b07324f5c278944311c64d2c24b417582ea3312278c0110e2e1b745458be6892f46e45eb43938cae0c3a166c3930bfa1702164c68926d505d629585f902e9001629584cb10be137c1c984e126a611c499a941311c6052c446934b2646529406e980101f6046c3e3883d092e17e4002419b8592066c66842c989e20e64cac81bd0022377416c86fd0dba35d49ac865f0b6a332c64889b513622f64166830f199215ec65b41fd8bd2233a0cdc1fd033665646ee83990bf2197c00886fd0dba577c29782c9199114becac8ddd03fa0e642fc865f08e223ac45598ed196d0b262bd940c83fb65641cc84f1037a34a423888e326964a1c5d282430692074e0bc94a90db2157a0cdd9591bba13c41cc86fd03362ffccbd8ba483371bf41cc8ddd037a6564278819b0bf2197c00881d31a3a577c9eb8d2683a765641cc84710dfa0e646ee81bd32b213c40cd85f900220b6436e88eb11d2238c44c928702ee07f45fc8b4903a61a5412183490f320d5c91c41fd8cf217e44f3977b25fa087cad080370cbe16d4122997b116a25341ff8401059249a20cdc5f90cbe07f40cd98ec83fb197c2da8d2917fe07f458444f180221b744268cb700221b74545839932b2197c0de85b517b20c3c64844818b6a0c3e0bc83fd32a2208444181c1a52249a2046c35902f2) (q (ReplayFast.packedGroup 6 0x16ec77580470fd237fc0188a770f52016c3da88592c620e8c039840d014a5bbc24a807d1c36112c06147e99dbe4d7c78446039dbe3c242dd88a90fd2180cb2c8dfe8c073b7c78488a90fd21ba4370875b209a393c74e8ea30b760e8c2f9840d087237d46fc8df71bda011c39e858b01ba33b42b38a3d19063784019892f2c5a180a51ecdf5008e37e437486f50a2a378c2748a3d2de122a62de8215115208a411181f11cfd22a610a85b90b7a3b0410d820f1d411fa63f4904d1c9e3b7c7848e9d1d4622a453b904d01aa00c476f85f32dd63baa53bd04d1dbe064c0c48e3b1d92399a454d04d1dbe22a453b8193031238ac7648e5694ef3b7c7848e9d11521fa482680d50062393c75185f32dd63ae2454c7e9209a035401886e90dc21d6c7278edf1e123a7475185bb1b5e22a471b9631074617cc03b840d1dca5514aa98e610f6e062453b48a9a09a03540188edf0e7a24bc0c481970be633b474e85bb2c620e8c03b840d0ace3a2430180471c8a320c71946038b72016c9d888591152126c24a86a31d2e180c6e9977330713a5e6e48e8b8e12653a744ce352a8a397a497c73d125e41326d7c7e9209a035401886e90dc21d6c7278edf1e123a7475181930be636bc39e892f925e259a6d7cdaf1dc91fa68268e4f1dbe3c2474e8ea32ca23a24b2687e91d7a36bc2f98ee49b5f08a4826819301aa00c476f80472aa61edc01887a90f8616f42dd9631074601e420680a5000e046c0f88e8a8fd3413476f8f091d3a5944744964d03263bd42c480d500621ba4370875b1c9e3a8c01f86f50b72162c75d873d04523adca508ee3008e554c3d4805b0f6e1f0c43d87e90a3a4f34b188e1300ca01e4906963d0a2a3a5c6d747e98c8219243f4853d1c8e139c025920d08e615faa50c5f31dbd3ade82681931dbe3c2474e80d52ce23adc2f98ee29d6f020401885bb2aa61edca2d80a49d13413406a80311c9e3b7c7848e9d0b7658c41d185f300ee1034aa296710102062405287b71d12554c772858b1dc53a2674482291d6d385611e932894ef0294b7780811c2a29dc73054919bd2594c6f64e898452088c75d96531d1151de5838b0d07562be2a34ce63030e38e2a33ce6303163b3a74cc047008a3a62727c15302a23af263ec0dd2cdd31ee7808e4f1dd531c62dc8c7118fa35242fc8c7aa8b710341d15449868e308a958c23d2561510e2cc8f0e98fb16e463e8c70a8671aecb1354218cae5f5aa06ce2712194fc67408a36a7d31ee405153cd8b760e8c779840d08725bbc6fb53a98b724ea29dbc3d12e594ea635c92bca7130d243b5536b8d3618629afc5bb2cb14cd6b208d0524b73c5492d8ef8a61b190431c85b90c2a4dac360504da09a3c3a948c04b0212066a922c0f12473059c0e5504d9dbe39e4b18807300ee5a247844ecb81d2072a764c1032c623a9e03b81249c871ba437a8e0b8096013c28a4e0781da10cc0584a77809229da3d6c53932ae14fa0cdc5bd0b7600e40cd4289845a0a243d64dd58102035c0514dd188960eb2100c28b2835003e10085c9001e0ec26e6c089265935262f485e71a09307660e81a3034a381a640c049009a0a8a4f7c6390dc2495a4f0c6e90dc21d5c3ac81631acd12666a48c810dd21b8424c87570eb20fcc4f08cfb0dee18e42dc925706fa343c0b38dcd13de18626e6c6410c721b0407895889903352467d84990c821bdc31c86e124ae343c64086bd0d8241344f7c23705fe2df44f78c389a9327744f084990dd21bdc2de86e11a921d5c3ac8c7f0476184415e807b03e2058c17f8e2718713526370863924ae343c24c86f70b7a3b5464082bb16fa07c41a782ff187132062dc8d0319f649146864c7f8dd216e437092390ead307672181af1c152eb60b88ae494ef00ec2de85bb0122040c0174a6f8462083a532c6f7133f16f4370975105fd25764ae8351068635224aecb3f068a2b9224cc4991e2a12643208639175a257435e8d0892bb2eb45328d09047229bc0b4831f0dee192c1b58337054a1b8431c925709320c2432086bb057a01741f793a5275629dc4ae935f133d299611c8a6f02d2126432086f70c7216e4370831730aa374435d82bd07de4e9453293aa975b1a6c6ea8317175a307476586e10c72495c63f8dcc975b375418b8c810dc218e492b8dcd0c961bdc2dc8ea706d60cdc76a8345175a34fa63fcc7f1da93a9e9488ec9069e3a9a764c2a7252130762dc8c1d183e179c60a4a6f89321ba4370875514de3b22765c6f71fb529be2de84990c72190435e82bb03e21bdc325836b066e1b843bc86bb0dd21d547498f1514de3b5412f8e0119f64c3418a971f1c193b266e88f149d2f3a5c7714dd19baa16e468299031ba13a8e75183df07ba3bc2751d51b1e013a762dd96289d2f3bdc2e48e9c9d033a0478a4e858b7216f4b0a4e819d4617247764dcd8b723732706cf151dbe16fc7494def9c7a592c735449999f6126418b963b18723a4c0f38b7c92df08f437485b90dc24f7c4b78ec6893316e430a823d209a186c03b831f2bd20fcc1f383cb0d364cd42de820f0c82192c37b86390d8213641b8836b2c560cdc24c8def17862a541a58b8e9bdf4e246a4835315c912667428e711d9a3b2c7408e971d92054c06e8045042e016c24c8859089a126c706957b1bdd4e261a48347167d27d6a6098770651) (ReplayFast.packedGroup 6 0x1ac75bcea9063e3a82759c03b007200f4817825f1e693aa601d803d1d470b94173902e9d4300ec01e913505d640f22e7c41d2bd225f226dc4db08391706161953089b717044a08069007600f401f806d2bca1de476991432096473437e84db03ce260c1ca84dd1302475c963855a89b726245268a1d05d20b8c38e84dd09b654822e0d5e9083b275c00a89630b9e00547338941083a257c1a785c0883b399c20e89409297179497e441d883a25f4bae89ba8b830054750896b1296260c38585c09d430054384894112c6170620e85c111d61fd412082a712fa09844dd4e9d802a258a2e7c9a3083a19642e7890f8696243a74bc1192f9d173e1ad85ce9d134bbc4e64e7f869e19942da81e71d12495493188eb0fea39fc45a4e89906e23a49314e7f8822099a538c68714e1173e12285ce883b26cc4e38e7f0ece01743368709002a258c4dd89a9128210744874e7fa92a273a733c03b007a001493c4e618e121994a1393509caf4b9cacb498f921e04644be4923924604644c74919922604644c0401592324d3c00a801302f924664d18941123225144d989bb12fa243c3868e569cbf264408c89289cbb19d43544e4f8cd61dda6d7c66926f1251601d803d12fd246648c89cf1b5e52544d9490186a2240248cc91912aa275c48c8e4f1b5e1c744a5894712a21c0c2658945127e0014c2a8e67282a0b04cab951e928b252c3378daf0e3a2514124836124fd25164a2862f1201246648c89d69c9348dc5fc49199c9e26ec6d78e4912323984380803b007a3974963898105fa397c7334e5d9b5e01a401e806d0ab6655ccad8e671cba4542733d5e9138d3986380803b007a260caf482fd144e397e184996a923300ec01e8919310a04644d94919923239840f382d91c9201a4035831f1cbd398696389129cbf01a401d803d00da156ccab902922760b9c8994e5d83ce260c6d78069007201b42ad995732b6264415b8f8d04b64662724ca032b5a264c0f38e489caf04646f24e49ab5a264c724834d12593926514803b007a39248124e4f93ae26ec4e78941136636bc727897d0f46243a727c395007200fc035806d2bd2187c4e386750bf25edc7c3825d2395392608c892c9c8f0e540f3914a9c8b13748ff4e37931217e44c84e358cea4c62719c04327e938ae01c803f1f2a4814209921c9c53079cc864e23a4a6499c5fc4e1d877e186a70dc6d126c9384e91b98909c0b17bc52244ef8dfe0bac17484ee9bff16d47544dfd83ce3d6a6fcc65f0cb229226fbd01d1eaa063485a41d3a70a18cc0e94df5835e41f26f8c5950f2137b60bc83fb253937ae8598fbd20f136be6d7929f13b937a60bc96110abd28660358a189bcb0d340b982f29bc700ec01c803d1e5e096c8154ddf872a02847b3475f8ebe447a6d7cdaf13b9374679390190312402a6d7cdaf1bbe37426f0c6591b85377e00a801302f537466d789b3139e3744034806d0646501c2ab803b007226dc29090e520ca3e340c6890e9ba301a403685890ab6273c4d1852b280536be6d789dc9b9b1bfcaef4dafa9de01ac34b83670492005c6d782a32736083a6d7c01526f534f633081e70b891faecab99408fcb0e5492a41cf8f46256a053d6ef089a34f2005c0d704b6073c3f587e510561edcc09800b014d31f635283dd055d2c2603880752c8602aa53bd507000a0bea51ecdb7161124be8fb844d23e921660af81ca8fd3057cb44449b81aa033c3f4965b1bbe126c6f188590346379242cd7331bf9126e06a87e90936596c3ef8dff019e377c1448deb10b237d42e48a3d009248344974a3d800216e401e8a450b7e37a2497c0d50fd237943f480d50936033c6ef965b125e069c6f8492f85165d546fe47e9819e1fa470e485988be16e42dd97068fd3373424d47df87e24ea2301c3810759126e06d8eb280033b7c453800084031ed43e19247014901661e7937280033b7c2dd969f0002085430185bd03e20162044c0e504010166742898c8003180c826800100b20584aa28e610346320c7244059800252847728059209a3b7c7848e9d1de2037478085bb2cda38dc01995530fbe0e8c21c8a771bf1016676f8f091d3a41340dd962a80033b7c7848e9d209a022482680010c063b7c7848e9d1d46528445487e902a616ec24d80330f52016c3da87c3107e0e8c76f8f091d3a5284826858b1dc63bd42c48153007e1ba437a840d087237dc0c98eb7014a5bbc003800b1c260164024920d0a3a14546e8857e89374134000858b0c063b7c7848e9d1d4652844548153061216ecb26965902c20e8c744892f1bee10343d487b51479000676f85bb28b63b7c7848e9d209a02247848edf1d3a3a8c30187e929420004454904d02a60c2463e8daf125e38043d4805b0f6a216451e849b1c665f0472e449b9d3a126c0b095451cd5126e2258e351c46126c22686a51c0a38a46e9c0e5282136be9af8ede98fb3c2476f8e9d1d46180ca5088a9209a054c2dd803309821f7c53b96591c0129de826819303890006454904d02a60c2476f8e9d007e16ecb1883a300ca01dc21c965b125e1ea402d87b510b212547718df7147a3a2472f8193014a5bbc0008e1309d248347234a3d83125afa497c033006a00c4a488de091533a1474c4089819631f4b2d80892d991fa676f85f3209a3b7c7848e9d1dee0374b2881531d46)))) (q (q (ReplayFast.packedGroup 6 0xe9c477982504d608347e6426d88fe196c00a801700d609b413888ef04163a6a478c65108851076153976a8033107402e801914d225f44ad800b083a29cc00a897b2eba295200cce9d0eee3af400c48d98cb2617200cc05d138e073c4be80191d3a19641ab959506c6268a00cc6952bc20064394805d0e5e5a540e78df9123a25f4385805d0ed2238c9a588d91a0a28e452489592bbd23664be870b00ba236497e8913139d236600a862b0cf249f44b640198d2a004c00a806701825a540e789b700d6005400b820b12fa1c2c26680190eef01744e34019803201b432c959711d6238c455934b0aba0fd431592fd0d56179423d954908e5073e00589d680d30ca40f3928711e10176034897d001601743368015002e01ac1058f4313ae258c4a089bb13522704120867f1cfd01a64e7897d00d21ddc03681cf2b8e155c46c803b136626dc4c7904291b3002c46c893312ad23661a78900839f01ac034831f125201a4036855b1366655c8eb400b807600f4005897f00ce002caf2801500d60afc496895f127e2644491400b925a073c034803b00da24bc00589871326156c4828982801724bc0058eb311b200ec035806d2bd2187c4aa895112322564837492f925e073cc58492f801624b40e7806900ce00e4035806d130e264c2ad89830a563e340cc8908801724b401d803d00160bf44be400b807e473401c8f7f007a450c0e7801500ce005c035806d125e57a4ad6861f04160afc26291df22ca46148e88413001524be034806b063d24b6034803d00d60b64496892f126e450c174831f234d24de49682d91d7124be49682d900d200ec0358eb7209524b6389925724ca19bc0e7856a92533aa47504923807200f4760491d932a290a48cc015002e01ac10597d09227256470249058a56419246cc8d90f2310743c848d9883a236453681cf14aa019c035806d2bd256b430f84c514d2281c2fc8e2a91b310744a287919432256a0e7c1cf0eef10744ee440f925e3fba13ac59526a21d5444185e52931073e0e782750cd61ddc389872925365d2c34485970b2a1b041b5875884eb103c0e7970b083a019c00c806b00da09d451789f9144e1ca442688d9141612fc51083c30c3211fc2f38f6524120eac50a4275881e073cb85841d002a019c035879112f6281c534893712b60afc15382748f23103c0e7970b0e260054035806d0e52213446c86190eaa146c482879126a625a2482d35313ed1e460e7872911b21a143c848d9909a005400b801900da1a3c75f47918996073c394840f2e161c4c035806d0c321d547b2851b26a628044fd88d913fd103e0e7970b083a0054034806700d601b49d58971143a27f4394884d141e103c52485cf88fe6182207c41d00d601a4033806d2756073c394884d141e287400a89710e265d2c33595c72746165c51995ed022e0eac52241cf937600540348067007601ac03681cf12ee2414207861f0b9e25a42b398f312d6257c15f893b0232378c81945cf802a103c4ba896b0bf2195c01d803f2f5e64441ca818d20ad103e00a841d12f61c0448c89692b9225aa0e7c41d039e29b42078919140628a438695c8881f073c4968d05145201ac036861f002a019c01e803f057e255415382751406159c8cd918b0b7e44b213ac039007e377a0e7c9b3083a09d449b840f2bd224644cd81cf140d103e20e8937007600e401f806b00da187c53485f9081e3aec82b8f870332472a207c41d007656b42b3917f20d109d600a8067007600e4035806d04ea63ccaf4861f057e103c4c483950bf2251c48982a7206a3db40cc9182881f019c13a801500d657a415f806d0c3e63cc207801500ce004c00b803f00d64f5c2bb80c5186608344ac916b231a09c47f8440f8996103c4948913308a2472207c06d00d2155c2078521147227ec4a786570bf265ca207c06b00da187c01f91fb1d92256213ac7010b9e57241ca8661081a0054033803b0072004c00b803f00d601b430f879127ae15dc06284bf186608344ac80b520ae3e1c7f891f922d6225472f8923081e09d4b8149598bf217a452c479180d601b430f839500d200ec01f85570f2217e472f8edf14711e461ca89588b9f01a4035806d13c6187c2e785571dca38dc4c089850ace48822e7c06b00da187c00a80670076004c39893d70aee03143c88eeb1402173c4fb85f901723e7a775c6450c6e00e401f8567088d3b96035806d13c6187c01d8ee5147224744fd85f90232159c8344ee580da01a42ab806b13c6187c29092c7007628042e785f920c5278e48c95c7122626044fd88cd0e4218bc4f14edf8a42414a769c66b0d121af2764c015002e006403695bf0d1e1cbc75fcc330aee0f04b064ebb883a281c1ca8a2e9313289c1ca8a008f4f0d1c0f387a7065124662b392428b9f24644fc441d92823a7420e8ebb1d7e26444c481e70b9d26464c882a7127d3afe20e8ebb00ce005403582bf007200f475f893f1d8344bc7b7825f23093afe4a08e9d083a3aec4c48067002a01ac15f803d1d7d2626033801500d60afc01e8a4912a22624153912f230a00ec01c825f05d63c8a75ec2a712813aee20e8e9d0d0600ec01e82fd06123aec38e89c71376250438086570bf20a9cae54ebb928a273a2e7c5cf007a450a2e7c039007a45b226dc25d1ec5107626d85cf083a5794af48eb980d2) (q (ReplayFast.packedGroup 6 0x4f0a521c00b2e31290600595f6947f002ca4b4a3980164f2a519c00b281128be00594229453002c9dc4a2780162e2246bc00b11ad28860059314943b002c9d24a1980164cea50ac00b255500be005802e80f7002c03d4a0f8eca05fa505c683136d280654181d7151927fe002836d13fe040c0be836d1401281e5c08b9f06962a0a500c02514025abc501c4d90eb9280617f82cf02fd27fe93682fd0dda0b4426c875693fb3dfc12d914293f71d8cc2c42118422514c118875c93f315142d446f18dea1bac37886e3149d27de00583ef272927c695081b5035a41fa4f1c5891af927760b9994693af198cbc3497d8cf225f202cc04700b117360b385cc8403035410049cf8e1e37923d3c2430f4d271e02393b693830b3c741448786b2121a313c6ff32f50956313825493770c8c66549b78e4a5d0a44dc70f113526ce384983892ef1a2c4bb49adac4600024d4c6f104d9268e3b28f0c85df0d04177499b8cce4e224cac1590395264e0ac9688871319141c449918e1629aa271c70d09c5075e33e81d6908f198442342f18e220bc2179c34105e5171633085c492c71c044b1411b8286046a487c0fb121d0eb607383ac8c070f3430140678816019a4c7c7311ce926260029434930f001466e42ff800a0bfa182c00506090c0600283008e33001438c4985808642b222ac72f08a9260e0d397fc93030014a1d497f800a5e2a4bec65d2b8925ee04b817c92f319b4c7e49778806606a405c66d10151b6e38486da92eb0014bc149738e6657724b8c0052b4d25b61af934085e30b0c17842f38e1e0bca4b5c7012b45258e38e977492b7002c1f9823b1769046e07c811a92b3040c9bd405981ba01624aac95912aa47144ab8963154a256c620866f187e495c2658713188e25a6cab93fc92c7079c8a481f7046a257e119837492b325548e292c712b2256e61d8aa50142004c7c2495992ae198c1a681e715ae2b4c8a4884703ee0974119918892af310c1a68adc92ab4714b0781f522925e2412c91892e560ce419d86e50c7e495a4a9d12523da06b4800495199123dcc5e08b3d310a372a4a7c353069e2ae22eec5dd11f1251e0b7832c928b42a47fe81a92241250685481af1ff924fe0d28fac9277068c8544937b1224a2cad0493380be006c055492f8dba1b8c28a492d82a605443a14929835a06ac7d74923a0024bfc856491da6a256ec05a4919b13e127c201868b0b7616e400096cf071e11ccabd98309227002cc4f88af0476127c345840320be11bcb8880e507ce4aac37086f50dd217f42a593270a2511b623684690ca5243e0c78ed886070014181490589fa3502480c15b026e04f4286957c91df4a9c236970c91b3182c770485d84ba06446ea484b80164a3a3c8c81b018e030c26184bd01261a34b8a477780165aea2edca1306f917369a385588afb195c32c8cf887370e041e6839a8a5b0f5401b80dd02a21ea222fc031019a1e721d6c45f01850e7601884c10f3a1edc41c96ef075a10341bf839c89df011c296851d2d79114603980710c39111e2e6857d089d105600586eb0eaa5c2411e885c85db1bfc385935484db058c53b426b8e42149caea420d8cee22ac73d847f2879073e139827122cd03167eb8fcf04de3f9a05fd1392b72472a04dc00b0de64c549a6406da096064c7bf406b829e03742c581952c35019e12580bf0135017638985e50bce1d543958c98807f002c03d85db04761d5a01ec00b01e64a342ed87568077002c0258e4c80730634b474015a8ae27c4bdf4013aa025ecc1bc400b8016004c160800530a9004e0e789bb0e0e197c00a801312c6091401c83591be500e6009890f039d00661a48d788027004c4d140178dfe4bf2009ce67001709ac3c8897d0016005401d803d0eee00fc9cd805d0072004c4bc896912e6196400c89770e3e41bc27791588027017400b806b002a1e4401f939b041a019c009405d8f2200fc9cd805d00d601b430c4067a3de09dc8bc40398f2200fc9cd877704d601744898067003229742f38a4c803300fc3c8801900ba00e2033c9ff0bce27f2009c0150026019c00c80c512fa00ec01e8fc91f3e0bac7f1403f8f220d8c3bb897d001600544eb896311b2268a01cc067007200fc03694892ed218dc3229575088e165c261426b84d600644d6426b80ce01b402e8019081a12fc00a8039007a01ac135897508fe0afc6cf893a84d709ac3348241082a0fdc3c8897d00ba002c136847f14ce498c47597e918662962136c06700ba005403582bf00da006420684bf002603144be803905da09b412d84511e310bb6334824100ce017400a806b057e1a141fb806d0032103425f897d001600ec01e903122563aac17682eb247e5f0c45e88eb0d561dac5334415909602e420a426b80ba002c4a9826b12ad212e3c8897d00ba002c23f847d14ce254c520870b069e15dc6bc8a3888a3005401d8039002e00f47958f5f1ed20ba41388a3e882b019c02e801500d60afc34283f700da006420684bf002603144be800b007600e401e803f1fda3c647e38f991faa114c20a825b05d60bb442593e712ad09b602e806700da006420684bf00260054062803d01723f1a135c65b12fa1c2c3b4847f0cb61a141fb806700da017400c840d097e1e440098015018a005c03588eb11c639ec45586ab0d4e179413684511c22) (ReplayFast.packedGroup 6 0x5e486a4a2f864205fc31b835706b218e418e991d063618fc19398d1195e320414d8a2f256a3b64107802d0052078426b86fb0e963b8686290e30d4a43c275dc71327b6255273ace751d763b7e1a38aa292bf0d5c76f81f70636257a76fc357062e0dd41bb823303e200a40ee956b060118d61a3863485df33345b682ef18513b66396983f0ea9320631f863719013afe1af8bc49d770d0473ace7516f93ade01b803500623d72678ccf1192a0d6c5ee4d159a2a3ace1ac835f194134565e28b4303ce2f7a657cbc516860d045e94a9b8e565ffc2f185df07ce212a4aac56b24c909e654d88f504f2497c1949437150109e65b48279195a2a6c4aa88f913ce30e46554955abca32ba13cd5e5195e19743958a9b11f20b643898eb31a2a126433a925712aa18dc1b08bf5054e090413c4eb38e562a6c47c87ff13ce0b6438981e72982179492b937d0c6e0c6c2ef81f703f222dc6468bd506c2452254dceb71d762da41948823110a3adc7598a9a9d7b179c4fa4eb3996a4f5c6538ca982f23aba54dcca919462da4af28ebd1d660ca4411888515365794ba48af095370ca4411888515365d2457b4a9b8652120c33b8823110a4a7c75f974915353b262bf8c329d7f1974194882111564ba275eceb71d7712646464eb9a9aa2006400939928ad3adeaf28eb3b1ce32ba755c19315450946013802d04a13aa6b4c801b2d8d3a8603c80750aa518d612186690c693a76a0a997518753a6e2ae83fb0abe05c45694e838522206c3294e7f86be2f1a73ac35b1685232616188c89233001416796fc9227244c48c98aa9ccf44dc8d182e9207d20f641e903e8b970d740bc85ca9c9b0b440f84e378a363582716c747110129060e481c7148229342a685a70d8929060e481c71482293425b95f89c5712e425b884b0eba1ae41bd4e03844a259a6e3c59127061dba61cc5e729811266bc98499119a30e26c5c1f1062663d26bdc56b30f1331e3818d7a982b1c0441b88990b861d040f2830905fd2edecab93fa913b362c6868cd715a2132c4b4486382e206fc94085608e8b406c0cb8f2889331d1443184990e26495c31f865527b65794466889d05b207ecbbb81f5182a39340b6833d0dda49ac71b81e70b6a0fec1ca87a32946211c89c8b391532225412b8bb6982b132c5cd8a9507f604640b884e3236e158a5dbc6792649227624c82d906c2583c0fa934f02da132c431870f0e2649949ed88cd0ad6399c5cd8a95072a5ef408c97ea90c7126438992570c7e4f6caf282d9119a2edc6e38d5d07f6364c59581fb069a04640508e2d2fba25f40b6934f1829126646684990996335a24cc4990e8b233466b44999c56233467d8499258e32d43d18ad0893333ec0f38d0d0e220b6424c876132ae1d146818809196a19bc568834d2c6e331c20192031346093498981f50aa244ea404c39527de528a3a2c66303ce16d4388871f0bd261c43a28895113a20244318e029ccf0b6446692c7313239346ae8b2b1cbf0d3408c80a12fb939360f385c51c6f49bc57b4e2b919a2df2708d2650efa1b94a794e058cde1df26fcc171069a42f26f9d35d01220a8a171c077287d0b8611b823d06050b7e17082df05c6411a170d02d05c244fa63ad52718ea1c446c84de58cf619d4a40438787da0e1c1d04de38cd61a2435d4ddf85fe0b441054ddd81f23b626ebc03101ae4dca660c0e32ced24b606e87430e7e24b466046298c5618a49fb47bdad82104c3de4dd5968a02e45c84dcba872106a67ed84f083531f648e944126a52f8e019814b01b61e723c4c22718f91e1e1ba86c784660bfa316c24906c20a7a20dc8fb31ce534c04388fb0f122f8c363841b11f61a043c387250c592f8e20d8be28d8f106c47d94e10d8d106e335841b0ef91bbe0b986ee883733f420d871327b616242b54d9fa4f6495a631cc45069a2b7a5e7cf8304be451a3d9c8fb179e1a0c12087850d9e1ecc1fd8cae979f2a641a68bce8ddf23ec411925c883723eca7098e71a0a33f4af4866b083622746318d9f0dde17946c894c11751367e20d88fb29c23014341977f0f0933f647d94e119fa1b1e47687870f121b1c31087691a1533f647d98e711da33f46cf93450f0e1e2436386210ed218b46834d9f91f6536267ec8fb0f1223ec476862117c653443c34be391f64cdc680441b8b12106c2b6462d99c64e3c662441b899623ec3c386c70f1218ac2ae888110be5fd49a28cfd17c6639ca7095e5083653846e5441b883618b40b98acc99fb23ecc73808697c7367c47d94e119fa0e4442d84cb29c2639c9a287870f121b1c31097f51b86106c64f862d9936579464e441b8d0618b42c487650ada2f8c12480872bca19ac66189d1240632c420d8cf697c72f8caf28be499fb23ec99b85891baa1e2433a8cfd2bca15b26eac8fb1b974cdc67f4d9f91f6208ca5b88fb0f1135f6b6296913046143a6bcc68b1acf19ac35d4cdd8cd61b02644c3f109891d1638095cf0e89311e412832e976b0a9cbd64405880a0e325c4c5c920b52e061b1929a94ef0d8ca39960694e71ca43ac4a6d85ae2862535c5e52bcd29a633d95b294cf1d4c1be4a5d8696251a52cc4cb2fe9278617387c88017002c4f04a558016375a4b7c00b12dd293e0058ddc949b002c6b346c580161b12524c00b293512b600584ac932f002c4cb4a458016))) (q (ReplayFast.packedGroup 6 0x18dcaf282cd1d76168c2a285950a8229ec420895595ee2bc430c8aea908321045b9935315092106af98b0b16562c9c58b86750f671c948d546198cea26da166cb97059907760ee81f480d30d0403445db8e264f6c2c4895482eb05d475d4391972e00b438993db04f230920bac17504eb12640bf417582fe0e4438992650f662e5c30c93db005a495c31c86370ec21e042cc859724765e340b697630b0e1cb4088937b02ea176c5608abd04ea2b1a2edc16d0e8a0dac199836101ea1bec2ed8a9b098e157c44288fb266e30c46678cf30f4632b20baca7d0e8a0dac1b080f50bb605d454d872316e90e4638992650f6616645cb8619063607dc91d93db2f1a05b401692570caa57942ba817f261e12641d1839110822d145c8c675010d2d164db8c2b1586329c3d18cda9083021c33a89b7160e35346c08dfd18b50e465b98a7d0e8a0d841c88d151082157c44288fb168a2e4460189b717452d165ca8b450e4a52ea5c8c39505de4104a7247b38c321c4c92b863f0c7a18dc3d98b91179e3aea68ac4cd09962e8a53dca7b1a2a3d841758f309a2b06640cb9020864b413c8e08f8303320c92640c36102fd2f3e18e831b02fe128c2d8847506da024419b82d702f9128e25484a300f52e4631e86370092013c23c4b478e1a1c4463c4b218e5a144476c8755077e4f7a3d9c713172e186418d81f7247600b49ed978d0f660c941b58ef114f90c9682791c1228e2f3c19247b38e264f6cbc68b970c3248ec01687b3107b4cc482747b3907a1c4c9ed8ebb2f1a2e5c30c923b02da00b492b86552bca0db42d8847b14f605fc1b08b47069a2c8444288fb0f6619d43c286d125b630925a3cb7302ea1b442af8b6d05de2da20bac17517222e74c3f8b46907b1c4c92b86370a822e5c30c923b27b6126466b8ca1320206141d184108e8b1d147a991010332406a3a2c83d032a1d12631d56324351866af2875d0e261d64396872924ae18f49ed92650c320f9c1f8856b18c616641bb837d0112136cb97858698c7579438992570c6e18f401687590dda1cb4395875d0c320f9c1f8871b02da11bc0bf84991fb6318a30cd5e50eba1c4c3ac872b2c3a1cb438d86ed02da00b492b863d0c6e499430c92bd00e20df4b4481cb261e05fc2d296cf09323f6c2378c639bca1e1447a9317294a26dcab48d689643529457dd75f0ac111f6245847d15fd2bb65908aed08fe2bea5cbc3170e26495c31c92652bca1d844af82d106022e5ca3f875d09b208dc30c80291d4d0b4637682d109b24df25cbc95f2cf209b40b180290e5a07c46c580790b46154a4afc3172b560bf41369474805b1c4c92b86390ec2257c01683172b560bf4136875894f73df48238193220d10468e4904709ba4752177c39511062204422885f29ca0664271402d805a257c1ab871327b6004c9328ebb05de3dfcc43904b0822226c8848193158d10461ab98872096450c0098f7f0822079c7559109113716648ee441186ae621c82580131efe10441b89109032629f2208d25916a10bbe1ab8ebb0e2649944af93db002657942088c6305de168c2a2859506ee5b2c640922e85df3aec38993db24ae18fc1ab95e50026257c01682ef0822318c68a83370dda49ac19d816d058207ec3ac875506120dc42f2889b2eda29ec1ca8b969137226c5598b0f1a7a2bc244dc89b18c265d46294c6396e631cc1a68b2688231c4caf2925727b600b475d926506ae0bbc152895f0026195431f8c6316e6255c24c833703f619d437682d724d639d43ac875506e2179472e88bd1d6e097c12b8e9121ee453491f819708222bba75bcf891f1a3d6479a84dd032a2c2a73aceb70b120d5c2d185a10a8a1654aa083772d9639d478c8f631f123e2c7ac8f351e7a088c1ea80dd032a052c02189669e33097c8ab4e75a2b2097c7ca4c6386ae1c4c9ed801312be3aecaf29257005a0bbc73a82a50caa18fc6318499067619d472e816d117a22ec98b92370f061b442af4c63805a1c4caf292570c6e19541ab895f054a5da46508c2318c62d9a73ac71324ca0d5c92b863f27b61794640875500ba1bb419b4c81b046541c2d18595272e3e248a6825f14f73e248899059229a065c192c2eb14f50bbe152863706ae5da4c688f0d05de179476f8b691e3219d4bda8b6c85df3c342da8327064a0a9431b83572ed2195473a8edf19020acc15a8a270eba0c241778b691e3219d496f4f19b2022a5276fc3411dbd3c365b9834131b116fe12f85bf16e53bd610782a29a2b2b7c5c58c451bfa345a631c1e72982450c41b8c63145f22fc72e44db80e601e415f402d8e260d5c932837506f20c7401696050b4a072a016c35706ea0c7401683790e26495c31f863924ca1d84c8e817f066e0b5c75d859902fa024426bd001036a42b2016ca2f06ae0dd418e831b06f2257c38992570c6e5da431f863924ca57943b0833b323a136c77a85a30b32072486a90bf1a2a320414d884b256a3b64107802d0052078426b86fb0e963b846318b8a9deb0d5c0e580e3145634548604ef1a3023bae8b6919e89b728bc5b3871324ae18e43b0835706ea0c74c8e837912be4f6c00986372ed2499477581cb01c628ac68a912f09b6450a775c5990362421c840825b1e753b960b88a7e945f0d5c1ba83790e26495c93295e50ec20c8475d85a30b4a16640bf8a2f195f) (q (ReplayFast.packedGroup 6 0x8cc11c82fc801f0f4c0074df5a1763f0c0d7907e9bcb3fdc0d490a281c30124070807a9b7317bc6dc4dd1a1c644640d190a2853b092c789829c9b9710bcba94bb98bf2179c5dc4d8b84b62dca6c4c0411f5504ce07c81329ad342bc0d490029a9f06a48554d3d852608aa667c3cb2d050c461ef8310898b03b4262452d8f8614b2656c50b027d0aae01b82aa946f13a451b4c7d82ce5b0a3c3c3130f0d31b63b185808f7b0f541c087bc98d718e4324844298cf1a641b44c5da2be08648bd4c5b85ce0bac89846f1aab20e6a283c5070de131460a89306989f165c21882e2988f08b410547cf8f9e0c2a4f1c4cb13c530c61af8bd4980736dc6c44ba38996372a460cba3032e23025f6c7330a292f3ea4e992a94db0d847ed89a32c1e29b25d1ce3f1ba1297e83990b303523ed24aac9550366069c0d88fa492ab37ac0d281a31f510036006895503463eba006d0b912aa3f02003ca5f09ba001c00687bc93fb3f642269190912b0884112912e8de73b0417bd16d13f90b460168acc811b57a45758a7d04860b445668acb14fa19740f286ed0dca4f6c92b8abd0c6e2b1c04685b50bf22b24c6b8673112a0fec99242d18de61bb437b86f905ee0b42314c62929192e5e6198c98972b199c12083fd0d0a2e5445a888311d64ce43659484972b1b5436495e296970c5c1bb4b458e4a2b0a590caeb16420d745684b2195d62bec1ab86ed32912bee1ac8a9895d70b3c55d4a9b899a50bc9ba486581d6219254bc5792d65235e71584b70972235c42582bb06f528162a28a0494f71c44a714a5582ca03c43bb409b8dee026a3f3d4a525ae50920f7c10329f507b60248a5480a3046c3e387b90fce07bc0f680510012028a53cc6490c8211ca3f6c0332a8d003e3f68839001d280607986b907e212fa4bec4e901f238624b6c1670aa5255e2c6892d0b1d25560d28df491fb01d4c53484794022a1a421c47f25b5207e3868711155d1e9e80690b303263d123d1c1e1041d1c5e09689ed034606a47db470f95722aa44b68a968ddf06340c4901a8d3f16042bf86952ed1186687791ed034e44922efc17902e22b6a2edd0ff235e162c8d645c582de06fc0cf439181c603941bd433188061a4423942f39116163a166c1e732750ac6050865d04860fec881817304eb220c44388450fea4e4c20c82650d425f1a12bc179188d05d68368187224901a68e6982d23a10176b629857074900b602e8175005a01a438992570c7e0cf4376827518fa2db2016c0690b6a05d4389925700ba2e5cab781f5269e126413a82b1005a19540f38df915320fec3418241249a220c47c83310ab901a602e8175056209d4af28b73010e4d3c1fd8ac7069a02840b88e5912fa2f7a02ec27502ea2e5caf282f300ba01a412b8d3f1a724a7c5f683fb15ba255c05081711cb225f212bc2f304ea0fec158802d28ca0ca205fcb2121e901a602e82f3056209d4016871324ae195405f82c306521e9c034881f0e361ca43968dff099a2c7a05fc2f3017e0ac413a8175172e57941668ad6817f0bcc15881e7327609d202ec2f304ea0fec1588175172e1c4c92b865527b657941c885c50b6a1c3c0f382cd15be19d456b84cb072a528c4048847112a146c992827900ba095c8a095b7017d0b3616687a31a5517161798391192d0b361a681e7059a477cadc9142859b1c4c92b863727b6179402e85e72a0e3264166872b252e177a1c8c2b104ea00b438992570caa4f6caf282c30682090c194882127261fd447e83910b6a1e9c4fa806904c24934395869f0cf62cb21c8c391014205ccbc74391b1ce2c9a179c02d056209d41fd82f316ce29f40b983432e8e1bba179cb7304ea1c4c1798b8f0e5231f45c142f384ea0fec15895e505860bcc5df929f1696519493442f396fa09d41fd82b1253e0bcc33c8b4285e72dcc01693851106221c38b9393286e29e2158cb9716a209d40ba8b970e26495c31f82b1067a1bb4614871318fa30ba158c275172e00b4af282b118c231141218ab331a25f9a158c275172e00b42ed82b104860bcc62f8aaf1e1a5f9a179c24307f62e5c38992570c6e16d41798aab02e60d1c31a97910cea335a179c2432fda220c9a842b187f62e5c3898c41188630fc265870d072a2a9474e8daf00ba210c28d981c84eb1c4c9ed8abd172e1c4c9ed8c250ec21c4caf292570c722e5c13a82b104f205d49ed82f316d10ac6bf7962502561cac15842f3869a0b346a7811902e2402a166c34d03ce621485e960b030e5404879427983ee56e418d875c84eb05d413a871327b605c455e4275972e1c4c92b863727b6499413a8499072216542a08c551aba2e6c68d8cd715ee04641794275972e00b438993db04ea09e46288dcb0996313213ac781172e00b4389926527b657942d185450b2a153c0958955217243440ca901282eb2e5c016871324ae195431b926527b657940b6978d02ea146cc1182cd04ea15142ca85410b8a29ec6298619189d29ee53d884118ce18646394a7b98c2186462d48418e1a49dcbde45c599ae2d9463c8c5515725ef41778f7884eb0b340b68b970e26495c32a93db2bca21045ae8c5118da31ac13a85b50cea3174bde83950b8a4b7c441884504a92106166816d172e00b438993db04ea106c6e5888509962bea166c71324ca05d4b57851b27b65e340b6802d24ae) (ReplayFast.packedGroup 6 0x506c49d502581ea11047eb8c332802102c78b96b29f13110461980f528023f5c63b86e90d2a1d8c2048f651f1129d61508a7488171a54b58840901c60304013840b32693f5e07a8fd70d36110480fd40100ea3d9415f501d9c7e3c5e78b800c9faf1104619940101ea1a6c2a88f651ebe031c7eb901d1eba3e9a80ed8b9302a16ba7ebc44101ea154434d8c331ebe5ac480c4d4f9a9e448a7e7cfc927f24a9a5dccbb916e50b8e1f782e29f9b035c06c91949e873d0c3ca406d80da44227aec3ef0b420b8a7a1c7970dda533a755c75718fb08dc8e9447d8442086c89440f588824b8c07a94891f920d8c34d854108fa3f347ae8c7d02fe003207ac69b08824b8c2a0847d1f9a0fac63e837d02d2154c3a98f5d27b23d0c25980f51f1a22947554f4387d63d0a7e6c6450c6e3f5c22185a12512471a7aec15d027600acb314c7d8c8a18dc7e6928918fa3d727e6c5a30b4e556a7d4c197032a3cd27d1c5a1097511f622094891e2e1104971869b1f521c4c7e78fcd08fa1534bf995f49f07052c0a8903c88fb3f3c2208fa90e264b8c34d84bb0ad23cbc7d1847d1a823e0a7e6cfcf1f5211043a6871325c64f647e68d410ae216bc9e787169f9b1a6c25d8fcc9f9f11047d4874d29120dbc22092e32d523f3c80cc5a31f313ea60168fa8801b00348774fa98ae23ea42a7854d0882150432092e30e521d8c34d901d088215047d4854f0c824f6497187290ec653f480c501d8b5e12fc073957f0e2d4066abf89409dc743ac835818d1f2135a64c3817e87330e6488448079ad2449a220c80702fe1102403cee30b3a0d8c2bc84412d365d8c4038e3ea02b42240d59188900f4e6ca088dd3114a01c434b8249100d3b8e77185509f4f3e346b48e750d4a3792771c4412d363e9c2ce85791dc61a5c452878f1c7d402e16194549dc7402c220445f8002259c22f83cd1dc5402eb03817e9fff033c06a8f1c9fe3064c7b742d585aa00ba7d3c4410e523c5c5084de59bca44627b3ccbb01722f72224d759089137ae9cd8dea9e875c8442544419a8211042ce8f430af254d46fa4f439f4e11042cd859508920fac2bc8f671e863d94061855702ba11042ce8df49ecf35042208fa70b36165422483eb0af216747a1929f019237d2220c44107de1a6c94491c708c615444b696a1005a15b438b4ea1830e065486a4441aa0a154494f84412cd235046fa44418aa23a8494f92890d360afc2a8802d253e3e9c944857f1ece15b434a840307e611047a198369ecf15b47cc4e599f1a3b847b381871cb1382647e837c983b30747044fef831a063c7bf4f4da02a06647a64fed828a05448454fe38d4a47ba7ebc63731b93f5618b82fe9f9f25b401683f31f9b15a47cc4941928243aa7e4c28b254d3f1e89091db031643aa7dfc0b1118100fe075803e9f7b009cc994dd19f1a3b840d18dd113da1a948574fb58316061c8244f959f6642ec83f81b1221d3e2e7b78f950d4a3e2a7d9cfb321b606ac83b4fb3834e4d227d7cf0506f53eae7d5903685c70b8c2ac4faba0de1a948304f9f834a3faa7ccd219233a1a949164df59bea3e647cf4fa79f5216542ce8fa69f5315aca828fa79a8224ea7d2c69b0b72474c92d4fa3a22e42dc80f8f57031a11f27cfcfbb035241da7ccc1a503463ec275bc0e5007d24ee49d91209cb340dc352906e93db3964862493b927643aa49fcf9921f91c5e75b8717127e27b2797cf2f22413d9e7708f8d030e41820e7c60f00f503160e780c51ece461a7ccd037030e43127c6d2a921f93cae097957294eb1a543b1840911be030431e802714ea64cc7954f8991be030431e802732693e1e83d81b51f7d3e0e86f81a3213d23c631f88f0914f229c7b64f438892009c1d04f3b832a434a3d1cf3b0f463dec0c490ce8f47062c7a14303a5461e8c1814f559eaa3c126e4cdc901853de6021909a9ee70a9c53e4f6d8c72192421f4e4d9c9a0c027b4c24f005d393672682fc9ecf09dc8ad4a4394860c021e2c69514ea0f126c4c0431b1101d603c80749ecb01cc03785569ebf0fcc30e807580ea155a75bc71720e93aae75b8eab210e068c8614f5da38e110a797d3b5202206247974f0582d20c7a460c8c11e093d6e1a18351193d3d5603c95609e87065c7a44f3ba20a3d5c0c890b69e571a54ac399369e4f41ec88581b1216d3c8e72d8e72839f073c0624f219dfe29e26abd7cb0d552cd62fc85ef1aad2bb634d8b3488fb1a6c576847d09062b9a59ad64916690f1e1f283c69e3306fc6dc4f13812a032276cc6570e02573caea4dc9804a024c4034dc199de120c662488f911e1aaa21dcdc9087637026c4c0471b11353e6a78ffe878b0f14c9b4ec1806600d40188f208bcf179c2fc8cfe9d6f43b40d190aa9d571a947554409873e0f942044a5f880611ca4aaca5f12a9188e31f86229d5743840d190a09d3b010c74e4ea783c200ba204c69508ea0e7c20483c488bf00dc06e845e9bd71a5c12349559bd625547d981b520e11efe04b802e83bb07740fa85bd0df5117e1ea896684b309645b940bb88be1efc05d4e9d808a01047d34811aace2042748cfd9218a06bc8444e75a1fa3f640d490889cb343f40d190889c7f27c47f5910f0352425a188c229062136e66dc8cec9c572a2c3ca87930c6e23ba6fec7c70f725b4252fc95514be06b40d58fa29bf3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362e73291371b163dda42ec85d21dd425640d86b70d625c3a42ed19f1f2641b48ee91b5121e53a442e507987be0f6c90b4fb9a3b664c48ce43ad875a009cb7447d79f72069c3eb4fb9a1b206b47dc4fe9856e5ca2644c0f30d7232223a5c74f0e961bea5d9d0bb1f8606cc8874b5da3da06ac8564a8997662d745444f879fd242540d4910c8bbb17e42ee4b5d97660d441a98b5c9ab741e47c39832955b56dc3ae4a89955a0d3c5444bb397662c8c1a68c6e9883310489c834f1ab531066378c4106922d7289ccbb3068234d2899c3a5074601e4b3f512d8a56149c58340ed81da44b2898cb21060144b6b9e812f2a9d44ae91190a909d2483a891c5812455447ebd08db2a23b3c3456e4ae395e62ba4553987b15dd2ade5718ab706822a4a59bcadf166e0d24547511786ba2aea885c077063d441e8ed9105a242065c7c850fba242065483550f3b1a22b7a5c5d8d117160d3462250ed95320d7c56850e1967e253c54a495d92ba312c1a58c8aa1bf3d6c6114c85990a2acc59b834515bd307e039990897df1c24632408597de307a041c085010622d2188c1550621430e076953aa17f1c24385c7070e16317a85ec24906c2485285bc35f153142d6a3a86ed24d90e361f483e3071941263339048a1570d7464f4bf1869229f2552c349069e2a925afcb5f17e1428637f94c897e30d7c5f847418e3a4bb43a04aa1954262fc5f8509f8cea4c12711c52b1c45426e5268754895f12d4257807a83b7076cba850358c2240d283ecfc1036a41f2843c63d0c8a1b02838c68b093e41c44575081a1de3e4c0c6906c97df0d745f74f698d16337224bc68720e5044e08984971ed20cfa839d073328941ee3208639261a1aea194c35d06524984a705075899618a23c8c0e70f211efe0d981b520e9060e0c1818502121efa83bc68d31393c9e83b8f26a0f341e40d581a91fcd41e684981ad1f5941de83b81ab0346435a83bd075034e424a7b5c3cf07aa47ca7abcf6b21f6035c7ab4f6b81b603547b5507387e60fbc36150578cda415a838d70f08e5418e024804f073d4186265987ca0bf483cac7917494bf1a2c52f505b8096012471f50598cda1b02210c4210d81415eaba86c0a0a748dc93a504fa88e222a826c65f1d15412632f8b72a08700b46875041aa023e4281ec4cb09c12fbe1af8beea06b5c8452650338cbe565260fcd4306b2307a818ce81148d3f5e7eb903ca05b009cb3197b0a0574db4142501fa03e449275bc0491d6d40a66dc848b01e90a3e14792a6851b0a3414385e2a04b3ff489081ad23d5407e83681931f25407632c936885070a0c1468652a0331c4c2ad4ff19f664492137d3bb04de09cc7e84fe39fc63fc40d881b31f613fc67dd81b520ed3f8e7f59097035e436a198c3bf06610ec61c083cd07613f5e0c98f749f9f3fc481b4a1994325f827dec18d1dc13ed6016856c9f4f03a491c4f89a2ae0ba48364f79821253ea790d1eb215206d47fe40a7879e029a5dac65d176908060c98200852303a414844759e4211d2099c14302653dce0af8eca8a631a2c29849a98dd626a21cec0cd073911563428454807b0fbc01e4f5f906e600a223c67d088d1fae38187ea814f0364053478981be1e226bac6731ae93d7687c908503523f4279dc35f06ba2f4a79acfe323c93c6e2c1922a9e2f036c06e91929d4f011c7bc44798c86193423c4dfda1d644840d28ffc9ba303c426149bb937633b26c4cf73153111d6324864108e9357e06c8dfc966b56942e140f5966a03d26acd2f325f639726a7c6370c7e0a6a17ecf8f21ce062488e408d85fa02341804c77846617c2597d72b307529d601993ac877b013cb5283bd1d4d180632b865d16e517c672681f689533e6c78d818d1f6d110601280aa881704bc19d43c7a77a4492171d3bd224103d66af8d5880271104009869b01ea407a148d6452ad5004e07a801302c65cec34d844118663d7c14896af2c263742148c0f50026058c34d844118663d7cb9d83c682830c5c1be40f5802611042a086410e521d8c13640139a820b8c00981410d36110407a8291087a10a420580eb00ea0afa224d1271f6a3cec80b42e381ea5ecc1484013802611040a082e30892110407a829100263f3cb95871685c7050407a82910026110434d82e301d611047e7953b00190b8e171973d0b5d0b8e63b86e918660b8ca008a7488174fe4141955e8523004c07a869b028212a420584410ec617c4a9a97372cd231dcb5982910dd255cca7c45f1888230cc34d8f5f1f4d12a6220922a8893112424e8550889316bc2a8440b88663d720a0c44125c603d4a9a94891e2e004e0a0844106de1e5c322863729125ac407a81670b9a168c0099759087d004e1b7801282831a6c0a0844118663d7cb5883c7a03217320a0c3c70882150432286370d3603d4971814101d2059c0e585a3087e02ac0139662878f540407a414187de169caae40f59a82102c07a8441186650042a88f650282031c06086951f7a502a0a0c14101ea15442d1844120390506220840b280203d42a884490c0230cc2d7849d078e3624c5c81413182162434d8f5f307617c46a7852f224a12a41148fff12cd11260b396b1089118062d7849d279d17c601980311e69102e6a0840a895318042f88b2e8817110461980f528023f5c205869b1f123d7417184a9204a) (ReplayFast.packedGroup 6 0xedc76b82bd015602c43368ed52d451746c1884030ba241c2888c427057a21645dcc1292221109e8fc8bb9084e05fca2288c0a22305fc6e2d1111b8947e6b128bb89c3b1a2434585829773109c5dc91f91c3a05fc1be80f1183e3ef45c58dc09c3b47e45dc842706fa0dd475180f11c3a1e3c82c51f9977201bc0954e1d81e21b0c84380e300e201cc2c185811c3a6392751cd7b02fe47e25dccbb92412109c2b58b6297733a8c8ff934728a24834904842702fe37045c585f10c3e1bcc7de8f33255a4fb45dc4ea3a41a4824213817f0d12641c7518dbaa43f0d341a18b8c9d473704adc86f31d462d42906d209084e47fc4ca9239241a05fc2b58ee2a41b109c2c1920d0b02485633792570dba1b8c28a845d0be660ba906c17f1f0147fe904842723fd482642c837ca40754dc2bf51ff82fe2302584c90112a9109e0948b0902fe109c633876306f23f1c3c798bd025e02c4ab986e1228e4f6c1db44278ec60df41ba94512a025b1c3c78365004a082c213866f27b6231637096a2884f5144b63802503e603a40979501247255ec1db856d1d9e109c4624c6781d233a2584c17f0b062c240748ce9132a540409791fb0cde1d84201837527b61b846338652a3f755ec1db8fe521aa06bc8484b098b02160c0bf837d161204a47e38e071ed247ec88594c4a3f7185472c8b8b21f52c261be817f076e43ec0b08b09063d3c962b687be9b773c946dd4d8b8c3e5312042c0851716362a8fcc56f076e294a5f6c3bf17d947de38e95c10e8547d691d8fa8a21708f4885861ea3ab19ac8ea9878a3e704648f8c34d2fb9475692b85a31b994696b1f8fa8a2234444c5b90baa223062c0cb8f4e9faf4444b958fd6a30f645c5b14fd79fae43fa888d11121fd458eb918fa8a28b62347138c709fff3ffc2fa8d049d433a840c790baa27b5cac7d4cfa900d9433e1db90fa9fff64646cb91269f533ea47ac819920453f9e7ff8fe71eb1433647e8122a02f062c80b5045aa024202807d06b21d6063c8ed4df7828e38ca0c3c1871bed09ee341827a84ef09bc8c4915d04ee3f62804c72d2e1214527c0c3b71b813d36813944916a13d1eabd908084b745148c3825b1f01236646c820a94a318fc5284d9b8d16366c36048d991b2084a7a0c0eb1e8d3c96792819103324022792cf25031e3d02799cf4d031e06447994f479c5a5ee2094c12b025201bcb6a4f2da0ce06647c74d038e3e340a722d75711e1231682291a5227a23126e6c6dd0dc6144a529cf7b1b9a433a3b5d0671c8a487a27fc71d0e4633fa0c9c4ff14a5061e0c38f2d0312403a0c3c193030e3d1a1dbc76b076d2f2e1e883d723e112561ed8495275e2f2a829c54b0a9201ea81fd101219a061c81f41cf8c1a073a81dc48316d5409e1a1834d16cd3d6e72d8e7098b7316c81382e52075303e2f785f9181d2f2e1ed853e918b23148b18bca9e574344823818d1ef938b60758f2a9b9b06348224dc1a1aa3fbc825426783ce198c133488d9b82341a445c4830b222234445931720a5223e447859085e7511c179420d8d1e1cbc1064c57a5b236ba312c1771b9a235431298e8989338b48dc4b5786a62d5a5e3c68304824caa2eec5dd31212ec62b691da95432a841a8834b178d2d6e5ad8bb0876f3d6c1db8c48929f315c4a7835116c9472e50e8374966b195c59a51c9854e2dca8e3d63f307519fe2db867f249946de4558bb4a35b1c9c68151938e4a464a436c24107fa21b436886d524826312436c3fd2672612444186cf10d92d6e1a8835316b5468e37f885290cf199c931824111d6238c4339796888b12c43368444a0c35c743ae409b8d26026a634c6933015315e645834d17852e7e62b834d173d2ec6634834d17612346349829e8fe304648304635868e0a9c132c24304ca1fc49a5928711a109d632e824302e6456c1fd80a104e9158e1fd8635068e158a76cc5f91db1466e39d82f08c630d0c16187110c610ac61a382b0a3271c7467045638d92158a6e2d1091efe062486a4b639f22183e8ed819920d510ee21d8dc4876f0d0c1a38b62870b1a441db860d3015081e103860f2f5501761c2805ca31b289c3aa518b8e121bfc69645638daa1b3c36b8562a1bf214c5b34dff8e3a53da16dc8990e0a195c2fc82db1bfd1dae1a590de8a6360c42e885308e2b1dac471934b02e615842af86330db21c528c1c1230e8946060168a3ca2ff1bb43ac45638c62158a53dc38f14f545f63419318a2d717e4a6051678e561a4c106c65b0419457e16187050c61456e26698c89caf1794c4f48b18dfe395cc4844c9899222c2076c0b1015603b4ab984270cda023c21f4497892e1b028a5d4691ce5451eb2e8e70a283212c1be50fba09644240c390d49ea762545b947a782c65f8a3b9c34b0cb21dca377c7a70dde3d4c0c38f2882eb05d487750c7a1f6476a05dc0410175191631e86450d7540e600283010dda1d5a7bbc6e30dd61d5a6c5cd8b22f93dc6866903f031a3dda6ddcf71207206348634db999da36e46dd4f359e6a46227decfab1f7a3e2a89dc72715370eac54d4a1394264b2289cc03325ee243a849c21b044a45727f3cfff019a3f0a635c001071e31aa7d6c07700de130a3dfc7bf1fce424c0d790d68f7f1efc7db81b11f5943666e78826948726240c28a42900708944014c6398c64492732c2370be1)) (q (ReplayFast.packedGroup 6 0x2ffe37086e90eb21d5437a8e430a1e2f844b742919e1e0a4471c8dfb0b2a2ffc7914dfb8dd21b843ac8e5502c237eca3a81229cab38e414881dc9c7338e42ca8f089c7338e46fdc64b1bf61bdc19e4e39852238e4045965f0dc21ba43aa86410c725cac36092951fa537ee3708f090dd216543ac8dfb02fe0a44712d1472cba39540c78e249c731ba432085b90dc21d542d9875907e21f7c86188cb27bd385e72d8f5b1bce064472a4dfba8ea58925ffc3e114f31ba437096af089b5f043ac429180020e3c37486e10b3216742cf93c70eb23db411e81651bf62ffc0748291311253e450a8a791cc63bcc77e8e391dce385c26e844d02e634725ffc59d0dc21ba43ac8dfb0b3205fc5ff8317065537ee32586f706da0cda5ffce631bf6063471c4265868e0992214d2570ad903ae80b84290d121d8c5ff80eb016219b4bd34bff8852405c5ff808f000a1a2483b90590ef215cc7e350778852405c5ff8e071f8d2ffe344972b2f422ffa832c01d00c20492814c0eb1c5a02c2214c08f000a1de42b68fc7202e05fc0f787652af6023c1678005218e5c8c2c085830ad64abc21498e4a03305fca9c92b2a02f023c00287790ada441a803ce0d25aa2dca2fec06500c617f2515ca2b20ed3ffe01481249f0355dcaac847688db1a243368469026211b2234c4690d16118cb8786c09ed355d42394f13a3ca162c8f34ef58d5e50c2638c46309752f2e0a3815120fd2c26584837a97670acc77a44218cda108432946bf9b6626ea21dc3db1795077e31f81de812f008c09f408f812e2ecc37b864b011e0cf4bd086410c725cac2dc8fd300e201cc30d86bf015e1b849ed85b91daa6234638835108753a86000838f2f1a5e847b64bb3811e025c1dd8ea11c223c4c37293db17653c4e3b280af067a191c127812f1c5a5b1cc614c5da1263172751d1d720ca063c8724bb3aa0202c4bd998c2835b2ecc0d681a71f753a862b683bb012e403c7b98fc69b83540405897b31b7362f41bd4bff8d8219b4bc643bb812e482c1dd461f83de431a21ed00703523e821ddc0972e56630c7e94097812e0cac5ff4391b17a0e4204bc097011e36e421e9451012e023c9a794450776187c7a083748c3f514404b808f2ade4d3c105934703760d5c1b78dc10c3e160c2c080871f7a5c6c9418a4502ce48526e0c087012e37044a78a890cea543c23d84831f7a2d5c30e8e7fa6661602236c65308da3c4a1ddc3bb012e023c6dcc36329d531b65f28bdb0a4e2f721ddc097011e2ffc1dd878f02be049c94182d711b7294419e43bb8b02023c04b956f17fe236c19c833b18da1bb437c82d7049e0af44ca923903961454030802f0776160a46dc08f012e55bca28934f04164d1c1b788db1b72160a46dc36f012e236c8074db98d163da43bc866b08ba1b74ca986bc97ff025c6e248db8b0622bc2b7443d812e23020eed6571bce39c40cc8e24813302640be409783ba025c37b864b066e023a1f0d6211ce5077604b8001071e1ba437a86e1011e1d941b181dd17fe160c21e83e1322e0db48a243e1811e025c000838f17fe0d8c2c183e1087b60c46dc4097811e2ffcbb18097268e514421e88db1d423a8c466861f0b061604a62820f288a39fc7a082490d320a8a7a0c0ef057d3a8e2b68bfe9d433a8caff4e7f887a0dd25cfc35316e52d5e5cf835116ad236e9a3930f0eca36e47508583074260c221ec097268e2ffc987808f0eca0d8c19a85831cfe15b41d0856b0cde100c221843d11b539fe73f8db8812f47d404b4f19ae523a8e9bd82d72855025e1bb808f17fe025c1f0c36107c243347d443e1a3ea0df204bd763261e27a43b28e1d1b7219b404b802f05ae39fc19b865106f23fa47508583093e60c4c7283e107413a86336939b2e2617449044e7f8eca0d8c19a97170b0536e66bd856e9b1703c49564c6da8a24d8c1ba4bffa30e441a5dcd0fb1d42405c8114b5f80ee01e418f442792ba109c55048d9886612ea462c0c9321e031a224d6ab247110f62308dd083bf077c46c442786b62d7c1a88e7e811f05fc213808f06e23714213808f06d60dc4075843d01621124bb893db27aa2192224c17f0ada3f1a21ec42701d6023c1b8817f0b0602ac09780b1004a006c011942d1f8e10f4224876127b61b847a08a490d322192224c17f219d0a0e0ad831e811f109c0bf88c505062ee42249451268e03bc0478c6d27364c8415f8a8b0dba3e049ed971b1b82021c5ff90291e6531b60478449084e03bc91c8995268e51445dc88c502fe160c2c08f81242a187cb8d8d8b1b822ffc5c58f3301ea122c6dc408f884e1124077945105062314047939b2af602ac09782bf004a1a5c77a408f8892109c077899528a223140bf8583015604bc05882bf011e1a648fd876127b619bc37086529773109c224878f81de2162224c37705072314213817f06de2ee48fc8fc701d602ac058957b1c0e023c21c843d05061d8c3c78f410dc231b48a3428382fe160c2c08331219e1d849ed86150dc243ec22482831716136c47e8f1920323ffa5dcc42706de2ee2636d257076d2316213817f057a444446291f923fe265491c8ea30cda4824be4849f18d648342c08c6d27361742906d2150ad948262bf97130b0547fe0bf9111118a23028fcc36f1181231670e8427057a02ac058866d23f21d844628778a3f3) (q (ReplayFast.packedGroup 6 0x454460404180820e72151c3cf09dd02fe6e680be853716245db42918dc61052144cb2f1f8d077637683bc8337086c186408b8cc20bba01ec70d101100060008f08800f129c2c34001800e1ba437a86f70b7a00040328063003a00f40ee85a32ad6555c28c81f112220c14047403d800201840328007007a156c000805f003602ac0cd808a83bb000472180070bfa013c026804b0b723c0c7288e81146e3bb20cdc00113d2385a045ce43000e17f4027804b0b72247c4988921124a17a463d403d800e00042fe804f009a012c37486f50b7200f428c808b0b42392c9f8408b800200f437a86e90a32018403280070aae16c201ec597000e00042fe859500ca41ec01e925b009e013440782a2807b390c00385fd009e012c2dc8a3b1496296c6a48c7a800327bc000400b8ef21852000c56d0002165c7874001852227bca21803d0002320c000961f2af63072000c1dd033603dcb95800700020e3c32086390b721b04005861524b6022cb2382d90512390400385b91b290a2600385b90c8218e436086151da23c0473b8ef700d638ea045c08b000e1bdc18298bd0155077632586f71c4a0cf400386410dee18e42de82892ea20c140ee9433000e4c3403b829a83bb1bdc18281dc853708ec003831e8513001c32086390b721b0430a83e124b62cda042c077055100f663585708017001c32086390b721b0430a9334800f001c005801d2ad6021437b803d24da2014a06403d8016018400e8085062e591c48681270989002e0058007007a09662d39244807b2eec003800b01e200f41f7884a807b001c0b2800b01e21ddc9e3400b8016001c37486e1007a09644ad875684b3002c01e80850dee29e417f950703bb389c551403d800e0dc40ee400b8dc21ba43ac8f09000e0dc400586e10c7210a2005c0070b32192400386e90dc21d544b78be10c8211bc2a08bff0c22021432586f70b720c5c1b68e85066e0a6caed94fd21da392c3878b1b162e2c6456c8ebd150d001e12c803d0dee267c0038061003a049c12c9665007a001c042940c800f096401e8a651e12096437486e1007a1d5c11d87df18fe18e4003808500020e3c32485b90b76599422f96030886002c829993305125cac296445f93d6096437486e1007a1d5c00383f318fe153c50e42a380020e3c2dc8e0d206100f6003847504b216f437b803d2ea20c1201ec639000e096411c8169010a00041c786492cca00f415196031eda0fbc262890885470964b3280070ea65ecc24d403d84b2001c0b480850dd21b8422f82a3122200f2151c00704b208e4000838f0c9218e4b0187530c82192c63586bb057e3a141b5957b0545126e0008ed51e2a38042df8e9288bf18e4370800724ae117c2d0857288bf0964b3286390dc2001c92b87530c821aec742836b131a21943c785730936001c3a98001071e39f404280370b7216ec2c48545326622a422f89ad028a350471048658c82192ca7c82a310c9131676a8e3d05d63a4a12cc37d062e001c3a984c52c8e0962262c37d098a25f421980070ea624524bec00712fa272437b82ff14f31ba432086390b721b843608eaa92fb001c0eec7531d8e496c0ee897c93930df4b2380070ea6496c763897d810a00041c78e0d164d0966000838f1d9e3ab47838e8d1db60962262cf091392001c37486e10eae25f41f786390c821af42d084c5122b077448a49eb8dc218e492b857292fb272492d86410c721b04042897c9393299c00349ad800200dc24d814b12cd25f60008b0f164e0e54578452d800239e477c8e931c7a39ac76182210a5a5a3a48ac001071e401a148c5951e1d0a2614882891d31229e18b8c408f1f379c00040079e1200b4003856c888f142c09e41dd8b7a54b2003cbbb000e0c7423d80850dd218e42dc86e10eaa27ac2f287df047a4f7c77784b1132e2494721891f122e245439383ab07ee111a003c6e10dd21d6471c858903ba001a1f0cecd1da226b471741dda78e190431c85b907c24a44b9586c103ba4f7a1f0c7370b1239e40008def1e050a4602380411c1d001e0008f0307ae021439b80011e063be471e80071c01091e6b88d9903ae36120eecbe10796021439b8001071e3c0c7208eed1c7a25f47284085852237ec0ee81672506077414882470f1e18e432086c1010a0c5c6fd86e90dee16e437088a70ead021612381dd05223dcc04242479bf607740b38291295e1bdc1488dfb03ba3e9c2de808506020c1418c81f0810b190431c86c103ba37ec1488001071e1ba432586f70b7216f437081f528a248e48e98fa501c61d5c1b68247066e5da404241dd9bf60f844e483e103ba37ec70396af1ca92726b578e1688eb0c5ca8341dd87c21ba437081dd0eae0c5c23a41dd9e1e07741488001071e192431c8c7d088627242b98a791e4531f66fd816307e61d4c37486410dee18e42dc86e108ea419401f86c1114f31f417f4475aa0e37ea0eec1dd1bf63bfc14886f50c7211d427e89c91172398c2b688a688eb37ec148857f2af611d2731cdfb07e61ba432086390dc25954a7c803f0d824a54a9d80ad00465a1c60e4e5b846e0bfa6f3ce6f1ce2379c2df8e769bf737ec5dd4e55a8ce39ca6fdcdfb1c730c5cb124dfb8dd21b843ac83e11bf601cc02f80f112de4f1a6fdc2910dd21b84674875887c337ec1f08ea1229537ee01682910ad9) (ReplayFast.packedGroup 6 0x2b82369c70915ca1c2c2ba86d28e172b9459e8b1f0a425012369cb0523722214476899b152917460d0809f0ae216c42e884cb15a21c2c33698bb2bda1dcca3d8575216e1f54c2486d30e462ac464c83451bd11f5656a8a9d15fa40cc554477383c6164a385c4cb0e1651ec2ba877315be2acc642835d02f2402a3b9c6592636614c56a470b899664fcc298ad88c933a2c58245d1962a2b5c2e88b0f03c662ec5858a9f0cbe0d6c43294930b2517460bc901c8343027c0d08ace87232a549318ab8834315c404f8ac1099616c43b28391034262ec2c9857509de46e444288fb15322b4449894ba8b270004336858708065c5c34588af20e238b42f988f08343132c0438659136613bc2ba81a089df2c044348b04872315c404f8ac10b621d941c8866d317657b454c90ed0b2651ec2ba84ef0d062afc53e866710d913be54a866709dd164e000866d0b0e17443458e2d115d0e4604f8ac10722021a277cb0521c23a2a1c8c6590b6206842ba89b3157d0bd64d98b0483432b44c9f8ac2813f027c2b885b103420bd41c8857902e21dcc44393931102217c44193910aee1624671970109de0d94c5d939b1a163404c678d0689df338c6858be7193e251c24398b319a90e46000857902e215dc3b1858906c64e6cb0786e12e022f9c05c84ef0d120b2423688cb20521c2c1c88fba89df021c6718d0b19aa478c68042f58b6215e40b88773110e4e4c2bb9479253e0bd45f38c9f25c249a217ad29f02e21dcc4418e7b06c64e6c6628be7316a338c1d58d008343027c2d8857902e215c432481a105ea62ec2779569110e22149c988ed0faa29742c98b428fab462c86f44ef8faa323c65b938716d50bd62bc817105ea55a444288ed09de021a17ac0871986323c32c86ff05e91f565eb8359191d06862d8857906c6583c37081a08e174acca368e4512e11b861b194ef121a51f446241a18aee0d8c2bc817103420e4485d90db1f6604e40d641a1834251b2324c09f0b6215e4a3c929f0aee19240bf86e9219d192694f817106c61b840d088c121b659a40d641a1a606229471f409f834205c4324870b013e15c42d885750ee6221447d94b51a1662445fc808731762fea324c09f140a524c38581a102e21dcca5c8c9f02e21dcc44288fb296a4e04662934506ae1924b078cd5186e34045f3820703e62dec9378cf88ee755a4a528d708e171c2c0d088050e2b334cc508b788e17027c502949302e21c2ca5298a1110a2dcc476865f21ba2d42385d0bf196e05c4ab4888511da214c5b641a18342343a2ddc66d2bd90bd61a587148343027c2d8857503420bd4291d8a116f90bd60b882f51ae655a444288ed10a62eaa0d0c09f292628140b881a1294a2214476847128c231e20d0c1a10cbe364a0d0c1711ae63194ab492d721b9027e2b8809f03410e76469892c834306841ce852302e216ec6c28db51b62529438e98bb110a620460645bb82e21c94757888511f652ec04398bb17cd148e33a8171213e36146da851f8e3a611a1cec98d02e2201468298bb0a3e62845d7839d1699147e6028d83073b0d7c50541a19a1e0bd40d0888511da214c5be42f58dfe1c246d1409f800215c42d88587013e19b40f188af0d1657b471685d0834305c4a528eaf1b0d027e2b8839d013e343c5c88171215626dc671409f8b62161c2dd80870e6e338c26681711d5e220c440888713ce217c40687d519aa27644ea8c3702321c442708b7b0a46147c1a68cf9034253040f3809f0bf64b3c17a45bb8b761c2a1cec39d0ee516ee85a947f0b7605041f692bc8ee7021c3b9898d19c91dce266898d02e2157c6508cd7110a23b43b9439d873a021a385c403216a2d2ca3f947d028216ec11d870b261e02240f796cf1ed11c2e167833d11fa136c9bf88f0873b19641ce898d1b0e25f4a0988bd0e15263632c867502e24c7a4bec98d30da361a385d47f28ea1c6c4be439d899a0e7445e931729790e7632c870b28fe0e744be470b933e505cc9f870a933f2634454c8e302e222a24bec97d16952636acb959117dd25f61b08357216a05042dd82a50bca356497c86a892eb0dac3ae496fa03a51c455949318e3a2b32484c0010d1618fc3288908922b18fc32386ba921b0d8c9cd869704922ecc975456382e6158a484c46908e5235e22f833e918b374c6dc941091534d2c75748659556565454f480f8d020d7c4364809954a63dc53f48058e3a1bfc9289778830f1484be78115030d1f7e0fd8bb88faf0004a7c97b316111e3e9818e3e8eef0d841bc474fb1324ae4460470f834a114a386c67532aa56a237bc71f0b791bd623f94568c93320c32446e9990623146fa4391a60638fc1c894108dc3584c324464bb14a3a6a324ce3f12b23e52320c6750cb2566231cd32f153117f600080e5205516fe3c0911728fa43b22dec673312513bead484ef2b2d16ee71c875c8b7356a44719237168a4bca2a0cdf51f923e52296ce592f66230228cc0010c2a5f7c39782fa89df0d2c8c544c59aa635cc9808baa8937349423f8d1a88eb11d43eb90b903663f0223ac7d72219117e372917e885353e4006813d2fe204fa20ac0010e9e24020d6c357035909d61a3827487df418c50c43e19482235a140d8a912e9077e14081de8337051c0cd43bd8e3a340a1cec7252359081e3498206861b4bd49df936485df)))) (q (q (ReplayFast.packedGroup 6 0x211420c847b0b6215e48f98c45108630f2178c2f10ace2da2178c56702fe0bc2262cb8d16a63a5c5c242f185de05c45b684cb2f7a2d9c1788a8b0e3618c45a842f182e25ef4016888727262204406885f09962d4408c87110c620bc439c84e10e76185a24dc65b0cc2363a177c2ef16d200143b0802d093605c46468087195632c41a385f921a5126e28c8c1f1f7d0ac6158808685df05c424d851f098a05c4bde888110be00143b0940106ca2dcc3eb82ef09c5147e0b8849b2f7a221c9c98883108a0fec043851f1b5e0ac464b451f8cb62d9c5a186790de9126e24d8b6d02e2131605080050ec250041b283770fae240479f8f4503563cda24dcb6d1922334431a8bd884eb09fc46680b6847f15e42d840b784fe02dc13a823f0ace57a455d8179093661d40bc8ae915562a141fd94592ef9126e57b8b1515722a5416183412e8908fe24d862b02e2529444393930ace57a411f84c5298e3232262cc3b0a3e2d5211fc171294a221c9c984c50232531c11f8b66898b220c42284c50c970fecaf48b531b5e310a315c56702e2192c6898b9324e60d1c4118885297a1584368862b2509192e0b883fb0ac2221447d88872726220c422866b2bd200b432594c7170634b405086690e3a1064a5d847b26c22faa325cc3f16b2147e1ae92708937335c2b3849b1a362e6caf48c550232273c6ae449b99ae05c4bde888110be132caf4802d2a2e126c08c84e1047e22044068b8f1782466c318449babd25ef4441884507f62d946d78c7884eb09fc05b8567093209d424d851f150200b4579871d2bd22a9c57787790cc61b947ed8a992976203c47c8ae713ce129cc948d788a3f4d44441888513ce23ec01695e90ef21b947ed8a9929761c7455a8a910fca2ca224dcae9150a0fec334802d16221c7458587790b6a1b947ed8bc7153109d613f80b70ace57a43bc86e5015e46946e2423f814247c20cec2c30232067205bc27f0ace08fc2cb80b702fe09d424d846915a5126e325851e84eb05fcb9e8dc4816f08fc2cb802d0ace5e4c24c982d09361d3c05b8ae315e102de13a80b7161d1d3e8b18bb8893758fcb12812b269e382211fc567047e126c28f864b15a661d4574464b8c9627eca658ade8c970fec33a864b0e3a62443f088f515ae4c5c9c2464b8cea00b45708b1106ba24c48d5451f805a2bdc59e8b39162a2b940bc97af1655126e01685672f2612640438ae304eb09d49a88ac084eb1264016888511f66244566423f8b62159c11f82750936021c01686750a3e1d3c38e98912622192a3a7c9f11732221c9c992728a3f19d468c851f1a25126e13a85b10936021a262c1732971126e0168675098a126c2b18b78898b6244988924a893700b469684cb171a210c69085751c6a34c213accb51a1216c43ef817107f61584441884504ea5ebc24d82b116e5126e265874f1a662e3c2ba849b25b509d669784c5175615d413a8d868fbf00b46828da31a8e0ac45e0464b8c961f7c26684cb0aea35324fdc3fb26a25dbc2b0474fa85234fa37ac24524d21b5c926423f805a159cbc9823f06c23704c4c8fa8847f159c3a7857509325e4c01686f50e3a27ec341823f18621e1447a93170d061c743efd8471126352a11fc4992f26021c34198910cb623e447a9317109e0fec36a88b50ac208fc0b687de93f7021cc4888f5262e492c5f98bc930f62fd237ac9b51a0a2f9465886f52efe173c66146f58cea1e1447c8e7b23561bd46b7474f8ace1264bc9802d23261d3c34189fb06be1e1450088f5327a3532500c6830f0a23d498b884f249234524fdc74f0d06464c8be9847194927c6a538d508e9f464c04389fb06ae1d3ca2e83791e3227c24fdd2f311ea4c5c5ec935117a927be1b18f4292eb28044ba49eba836248a14bd3cf052e25f24ecc10905524d5c47944b3b11e2b0a219c36b066d0806100887284ff09fc04f85970b1215c4206849d096610cc89292251f26054c06a81c50fba1ed405296ef00fa030c800446982f243ba000c00108d11ab600086ac93ab000481449c980023bd2210c001084111b6000846c81d7000407541938002064a076c00101d91d2e000874a935b000484a41838002060a4d4c0011ad1268e0009818933f00047154987800229b214ec001053925f60008e8292bf00044af490180022402477c00111dd25ee00089a28f2300043c84971800227ea4a3c001135109b6000826c921b0004bd348df80026472462c001149121b6000984290d30004b86429580020a52432c0012e2d214e000898688b7000422d428580020a12088c00102210bee00082fa908f0004b5347d5800257f23b9c0012af91c2e00095808df70004ac146e18002237a083c001020d1b4e00092ae8cfb00049604653800225ea31cc0010ca5174600086fa85931964c70427f813e15c42cb8433224a3e4c0cb91dc834305c4a45411786260c544cb409f813e2b3c0d0809f0ae216c42bc857704fe2b04a0987fb157e26cc32c811731762b2a13fc5b10aee15e41b1939b2c1e09fc2e88abf13662e5432c808705921794423427f8c722a6439486e0822f2a64342811701720e9c33e872f04fd19f633e8ac284ff1a3c9cd85e306ae07e413f8245157519f61d58ac88ba32be4586867d15f22c1ca3b80b908ad068604f8acf0342027c2e88ac10b62132c369886930a6) (q (ReplayFast.packedGroup 6 0x4b1c64e8c9719223234bd78171157507f634481fd193e09463bc98790dba11a20fec2bd0576178c64e8bd316ce0904ae38c93054a00643f28c8f28be1ff43f392e5069e308c3888251193207f464b47e797a6323c05c92a71fc91f9625385790b5d1f7e0c385b28fb7151400947d7800a51e4726875702c629322f1ca27016e061c5144389990637d2128c72f0d121d8cbe885e3071218241e0825113911f4e05b85ac8e2308b438847c581d6077a3a3c363134e0dbc3a387d3005a1f144ed47d3974a270c024804b00c601944e9861b137a17a440347c58692250a3a3c04b06de01241cc427f8b32165413f473b80964f0239cc97f1231114e2298e7b2c5d1c9e00994788deb42f49b0881b10d919ce05b85aa890f17e438e9897059e0d5c4c08e1e85e7132c17944699be202da12bc24304ad1156a8992b684cb2b04963802d159a2b0c55e9429158d077e0ef872704ca004c56542658dea11a43a386730e5e2a2c54c8c3303be2334132959f048a4e6c1ab80b90e9e179422a847b0b6606ec24346f588d2112c3938ec90ce511a60ef8acb0e8e1c9c23487470ce61cbc54586f515311c9e339872f15162a649cd83571866077c46693d70aee1c9c56f8ad515b6120c75c8a7e8e4f077c56586730e5e2a2c6198577005a1ce451e46739592077c565874714fa16dc32e867327ae1e2c54c830f157d19ce16887470ce611a600988cd157e2b0c3938ac50af205fc23447278a4e5012339ca7d0cba19cc1688747048616dc56198cf11420ff491f44c98b6e1c9c26488ce84cb166413241df8e7657a433586890ec21d1c564872f18664e6c54583570e9e17947698de32dee228c15e83e303be1df442886388e9f2b1c55189f514f91d1e4668aba8e77233455d802d159a16dcaf4871f15822a8c161873b0e8e2afc44093d719522b0a39dcaa30586312239cca990dea0c840bf81791cd21ce455f93d7002644b4872473990fa0c3c32e8a848deb19e401682451522197437a8af32b5a2c4455a825785860d0412b46f5a93e220c44393930de91cae2da85f9115913b644287a510de3abc2c781a309d91c562a4854b23951c461158dde8e1b09bc8c4470986e238fa368c17321d51a860918e9e8d0f1a1c6a48c170bf23062343cc13181e3042325c0050e5a0c5ca3a87570a962932321c809156d10b68108f9d034a404a20fc42d083e18e2320c5430a8e2872277c6ff27c910a605b85a1078a151c2a186c50bca28742ca851b08521d9c2b898bb115e232c32186870c8213bc37f83bd0e7e23543d0948506f20df41ab95432a4600141678ba10326192c69444ef8d42132c686871509fe26d4c2484ee8d431c54588464b915e62ecbc2464182fe0da41bd8ff108ea23949ab463582fe43bc318c179175914060ae85010aae65bc1f986448c57165405b417582fe05d21e2c429016e00641e285951eca01d4315948328023c1415f837c8c573d946a0862b23260f1c491852302da5abcabd947d203e25ba315cd41078e248cb57957b203e2b422dcc22f2f39147e1bb808906f90f1605b85950b71006605b8429003201d428f8f650b2a0f1230bc6c32d960df22dcc17f1a820f1a00cc429016e16e42ca80191eca0f166a08522812b031c0608027012a0f1200cd8bb280200622dcc0b70b2a1e042dc8f3b06d247b22dcc767317615c2291c9eb078d147e15b947d06c23eba214c51f085202dc2a2801315a2148c66b451f816e15146a084290b2a19041e340199942335c65a8ce516fa1c2400c451995760d6c54c43ef9e763acc5f44185816e15146a0859507de146405b85950a8a3504619872b06d2081c5138693078e248c0c28293017a5ae42f14429898a021a1f7c4c5016e151421480b70b2a15141f7854f0a9a28cc1b48d410a3305fc7f843ef898a02dc2a283ef0853004c04343ef87de131405b85450b4216540bf851906f2147c1ab83690852100c3e986992af611bcc99802b2cf22302214c0870cb21c340b884290ac71f9c7458ba08a3f14641bc835715a216e4565451982821d9c1db8808898b02dc2a7854d0b42287453386c487df1d9c2b8423f894e08fa104c4d504120fba214cd2f11c22eaa1f0c3e1094e12e425b897522810bc6480875885631cb451c885284eb19d4c924187a0c20df205bc27f0ace061c55e827f016e09d4132818715762b04c158881110e4e4c01695e905e1061e13f80b704ea09940c38567191a0ac42b395e9184a10a45b442b18ace57a41588b92830f09fc05b827504ca1314132851f02fe440c440885f02e619ac34495c70ace1d84af4802d1346158c0c38c2b0a322dba2b1cc350a322de228fd5c72bd200b46698cc902e613348ad87211852409c8af44c5992205c4bde888110be220c42295c72bd200b43258e5f098914661a180a104861f12132c56704ca2af413282ef85de2b02178c4cb159a1c0c55182c3296249a41788ac885df2b2c0168acd05de2b1a178c7db15310bbe2fc891c84cb05fc2b382f104ca0bbc1588c8d184a10a61218171104a1ce2158c1711a26313412187391046221475795691a9a4f5c6a5426585e2159c0bf82ef02fe146415882650486158c0b880a10cd210a428f87391851147e1fd88211046211444284192ad21a846b644298af24f5c2148f4a8a3305c4050866907f6324426597bd1106) (ReplayFast.packedGroup 6 0xfe82d85450e76012c02790090b3200fa06fca091462247452b403f8092012c1b689e90f7d0086135802101be12c40f1803f0e5a1d2407083190b0e16c2070c66d0d162434457403f807e12c4b85809f01c2008406f84b10b76078c07483a90b3215d41c397b10c4603b21c3d2cb206a0e1c0ac88b88753038401f83938e762902070c03f0962038413581e30b2616c418cc02101be071c07486110c264dda070c66d096216ec01f85a9118e25dc258803f0b5209ac2c3403f8042037c30986110a9e1d342a284b101c25b6401f861681c309ac01080df0c2618442a780e10a8a12c465f8587135e013c6944251809637d2122c729002222ca010d70b04a20c6452080df12f25c2c2588251063216640108cbf20ca5a7c4789057048a27a41b790b506760edc7954245a0ca013c024891b048a245a18cc4b1013d09ae394868911660044465425181be25e425885bb03c6146c2a287490b4609b42ca93590a62407cb8580df0bca12c42dd84c504a2247c492891712721b645344251926a247c49289211236245c38384c8813f027c2d94245881e27cc26e8ff883fb326469381d71a39037e0fe8a41314612c432280df088a0184031806526fd07f6c5184b101be16cc2a68645088a19b421f83a1004e4cb20f2cc591d16319206fc1e50962037a0f2c4b10cda1aecc51854f0a9a1b1415d81e481bf628c06f970b013d0796010937f074255d206fc371281d02a63ae83710b6500de27b84f509a6135427985490e5a152c75b854509ce112c237863d0806495c1d0856924324674907920121523a9c7b580df0c0600dc41d883f0f6a02a410a805b0286051c83591b306325e8a054c54b0a92012407090531f723e440718d650151070e34c8693259507062a285770b59061e2b48716812b023c8774017876e190a008c01106ca0d5c04a801711c22d0c5bc82450dfe3bec53e41858ee6205200bc09500221d1c1b5836506c60dbc1ab8187002e021c0e087db030a1f7a0e0cbdd03820d245b841c1848a1b6c6654017857a0aec00b85e3209230b4aca8bdc830f0254008874706d60d941b783570382061c04382bd0576005c82488e10385061e39482a5002651e43ac875d0dfa17940c381e48383162404a80110e8e0dac1b2836306de0d5c9eb92a70382021c32c81fd04a20d245b589b316d909467f29109047f069486a41c1a7ae4a9c15e82bb0c96414c8248187038107f61b293d7254e0dac2c48729012a00441b783570d3607f42a495551fe60e646f28349207507f615294790eb21d7437e85e5259a07945ee8cbb145a30b20f2d235068a4bf433c8bc483831d9c13c81c103860d2491a41c396a256545a141c196e23d9c6738c2d18823f1204ac1c1057a00441b2836f054a0d5c0e185892b8e07945f38ce3048a05e426681fd198a5c04253823f2b7e025420441fda8be0ff443f87fa83cb1a2412841c386de0dac3a380110382070c1d4836f00220d8c677817903ca1e34567817f290d07961b5801106de1d1c0e081c326b203ac56741c385760af4016801716f630dc12b8cd4838300441b2836f054a0d5c04381c1005a2f9c12281790386079466297c519a9070e0bc8245005a070c9eb801328f24b8466a88252765070e662888d1002517a0e0c08700220d941b782a506ae070c0f281fd17ce3314122945f0ff64c5c92f817907fa07020fed2c703fa330c65e8ca3303e32da0fec1fd19562f542da839283fb07f47478bd883fb196c2e78481199907969eb85790fcd070e4dd808700220dac1b2836f06ae070c32b81e527ae33dc65e887d19990796043835706de0d941b580110386195c00981e503fa33dc65e8bdf19b64a9c05c886a83cb021c1ab836f06ca0dac00881c30cba2dea0e1c087054a070c0f293d7002607f46858ce30a4e446c0bc90e50a3e4c0c7fd81a927a507f69eb801319ee336c293911b037e077a0f2c087197a2f7c34280b90906355a0e1c087054a070c5f38d0b048a19e42fc86a9117e22ec44c87f904d6517c67193d71989070e04381c317ca19e43b182a503ca1aa435598e30bca179c2418cb12fa2330c337991e83cb2f9445e931724be239a0e1c0870bf207944b0896503fa2f6c63680130e42475c913911b235e3b6429d815103860b941108cce83fb4f5c5eb97db117a4c5cba481de83cb17e438082a50cf21aa445f88bd117620dc44c925f0ff2170c0f282a504d60914a2f81fd02f249a49ff82c105fe30aa0fed3d7048a05e493493ff05820bfc61340118e8e0dac1b2836306de0a941ab8bd303fa32540088c9f005a327464b8469193619e432b85f90d5222fc45d88990ff221241358c9327ae323c05c848325ba517a234c02d07531de436e87c526b100460fe8c95134a2f4c4d082a500221a6c15e82bb16ce090433383a9193a1bfc3b488eb11d223b43ff88990f4a517c64793d719261c8429393e112ad0ea65b38017192e308c931834f2eb5005e39487d68023326c1d48c9d0dfe2f4c33c82a5002e17bc64c868f0e5e00445b343a9993619645e98679054a1ca41d4801327ae32444d98c8e87531d643ae86fd129507f65e981fd193619e42348c9f0fca3274ade87db030a323c64885b3017211ec1d447e5993611a464f8bd30cf20a943f286ff078a4bf42bb85ef172d1f9e00987d28fcb64b455d4469805a))) (q (ReplayFast.packedGroup 6 0x4ca2261c01b147d130600d8a3888e7006c519439f803628a2128c01b144d05f600d8a208223006c50e402f803600ba03dc01b00f5018600d884a80bf044480c404b825e2fda024cc15117d007e3288472803b160c288401b93d2018402f801b0396094200dc39f003e166400e801b0092012c0be8940803f006c00e817d003d128e2ce85a324551286827858c892b48944e29210891b112c261414d828e0532242c48324391206120867e88ab624438e845483ab075445a44799cfe160a00fc0490096007c85681af21dd0e7e4f482518092094216ac74b09d505ee2f5876e821f043c16a817a83db1c74ae88e1e806f1ccc3489333298a5ffc11883f3006e151c24084a300f642c423780e5210d00de01b98c702ba53149d38691298a4ccc1188037318e05743a6839f03da11e40c2439f88de193446f4037a98a0fcc99982310e661a44bff839f274e01ec30384f7006e12840f6971b12450e7e27b86e30d220e7c237948f0c7a12121cfd05d0dc653141cf93f30d6612169e892f0873f5f7ca6240378dc600dc1cf4481a98a4ccc1188545298511a62fc95ca88a71a0405c8452888b17cc484442d8b3218aa04dc361013650aa207c82111f24e2a204c88311f2386c2ae43e182a2036c70143c38d3218b21dbc22504521aa21d4cf13221d0e868878f9f21b500060008df485f3038c42c42938ec219ac462426f801a320c2164197a17243440ca819720263d2c641957b0019066ea0e94ff0e621dca0c2c1850a063502032c2cf1fa9018ec03875c80b30b4c180404f87e201bc42886ad1f5a313c2308638809b1bc408e401f9266007c7e18f1d1fca065c488401f9e3a007c7ef804d003a013c7d0942d05f23f2c7f2825f06e20db4035829904de24f2027c01f1fbe01341b8836d1fca01ac14c819904de241a00fc01f20ca3e840258fb1009e013409981471fa2086c3e7401f803e018c16c805905b20a4a027c061003a013c16c898b009e0b6400f806305d201660f98fca809f012c7d8804f1fea40042748ffb09ce01347e8806100ca0e8402c881703361cdc2ac85951ff901660278ff51fee0f3c026804b11fe3ec480084e91ff63f4410d81470bb201649b98fc30b3a26e42428493091a26bc4e58a5f13550e860258fb1009e3fd480084e91ff6139c03080650b36154a149c061003a287a0a6c21b1c65052e1ed81550f55020eabd8dc480d701ac87e814d2112052c0418e91218a06c48c4836d22f6051c8cf80e300863ad49a38859247255ec1c59185206e46647b791951f9a0b9c019831107b6468489c8c5d112a0a4c0ec87ae8107467c8ce808300d643f40a6814b02fe15b42b588cd005a4f6c2c08449125d020e8ce806b21fa05348448cc11fb206d48c4814b2dc63204a28976309ce13e42848505230a4a948cc808322f6082c0a4903718ba0b9c3e781328727008cb40438b88c61e420a6c14b029a46540788994864f17cc461414d860e4314641903702b206ec0a59185064e225c8bd814d121e1f0441c813729fe00a4273919f0a1613f48c89199008e0f44a2881cb268e032c071838b22720eccb6b8c5c864f461418390c502b204dc085833923120c9c6419037031e2aea1c5c44b13fa467cb79850b14c10c1e084941c8297052c03590fc85f701e410a83c106fe0aaa0a5d19f0b3246720a2c42f3111030e00282fa810726a4c8b406b8376030c4f68e7500d655ec4ac8fce80d746740dd80c31cea0e840619089037627b473a919f12b240dc07c901507525ccc8ca838b0122052c0d18043028a3ac403591a10d860e4c4b384c1320a1edc043848b0d3a1a8c052808311065292035c0c3211206ec4f68e75233e256481b80f9230a0c1cb999195076e466403582d905d656e489743b782d216543a993a68727088c10e912f1a7a4572183c0c3037639d41d4839322f606ec06189ed1cea0ea4844919f2e6646541c580910296012402181450b164664b579037148646146ee87c72a9a4dcc897830718b90ea601883a1aaf63dba1c9c0c32112467c0dd8e7513da02440a5814522f65ccc8ca838b00863144897901512ce34f462e438b87b60f3c1ea91992322463c191c46b09f218ea061d19f018606ec9ab837c8203118c2cb83e90f21030e1c59199028a06ec015802301ee0404084893f218a06940d38fd92312052c061846308d646548c8858b008e0c8caed813d206e466403b806f01820a4c62e83932d390c8e8cc83db0896040481b80f70056139c2ba967d0646646ca2d84948187042486281a51fb206ec080893f206e03dc011802b07164664061807300de039c8ca858b07b604f4273967d07270e84c8d438b920a467a0a5c0cb01ba030c2319194828b05140a59089190640da1c3c0f92a9a0ba4c894319837637942c5983c84d763fc3bc40df8392071c03d40a98d7216ca01fc5450e5a00fc3b886e31c161d7405486c3096e12e442540a981be151401f875d04721cb43b886e31c160c7405b89970151037e2a2803f0eba0dc42a2803f0d86167c1c9403f805a00fc01085710a8a037c52085b281bf00842b880df0a8a00fc2cf83e081bf151406f86110c26181c4fc85ad148a0e2a06fc4a731a502d6bd483c2807f00844d585450042571c2f280df00961cb40278515098e181c01f8357109e220c44289e711f64cdc51280b5148d) (q (ReplayFast.packedGroup 6 0x180424c8675005a080c1ca93513276220c422924d04aa2de2101d2c7005a32c20fac0af093200b404d8db7258e180433a8203058a07d4acd97b705823f6c61842c5893202bc016809b1b6e4b1c3008203090e0a9416285f90e3a19d4c48987b0fc223e433f91b717910b160168361049251f493f837506f215ec6a74203893200b404d8db7015e4b1c38e8675308e1f8457741f58e3a17e47af8a2e813702bc24c83a301361624cab87030e3a19d4265992b20ea1284179845532b623e447b88f50dae0b0435287ff262e0b747ed94a513062f3204dc3a3093202bc33a802d186a31d404d878311f223dc47a89e70ffe22ac42f9317099641d452c855d05820b1c16283ff08023f6c4da89d117ca33dc3cf8b790fde2ed445b8c390bf6080a04dc0af09321c8c0168589076a33fc0fa866f01350ed624c802d136a464c27f8ba3083605b4442956f23724c4c66143a3874651f424c802d136a2e8c0b694f487471264057989111ee1c742c499570e06217c44c8cc70612262408a903c83eb26ec658887519ed00de01b8264815f07d40578087258e00b43b087792bd21b940478fdb1226023c1ce832b2c7e1ba21ced1dd20da063c0ca819921de44949058f9283eb07d456042df81c2160a0fac499005a02bc20692c7147a07d424c87790dca3f6c54c86830dfa57a40168a3d05a2132c38e96010a5664acc398629288e128447b86d710b6234c16e84e5121624b20facd05161e24ac493871d0a5661cc38184cb073a0bca057d777093200b432583a32f2607d42e08617085a02bc01e80b70b4a54041da8d05161e2acc38e862309960b7c31443b5838e5ddcbc981f5093219ac3bc86f523aa1b9454c835f064a0dbc15488da815f0e8c2e0842d2f26185cbbb81f50c961264016864d0cd61de437a86dd0dc61b9405783b50c36329432e80a10cf23cc47be8f6105d630d232ecba9173a2d240b8901f0e3a06ec0dc461b8cd61bd43bc86e50dc60ed4bc286dd1afa1a3c08c865d16e641547ce83951ba90ed6335802d0ec2633434584a7129225cc15d8869076a186a347c7790dba1b8c33586f5093200b461a871d0cf219fe5a0987f16a919e680f8ef10b46071c0e483710576143c50a91728c9b19344d88c5316c231cc26583fb02e2315cbdd465d869a411a326cba718c2363c1a681e7227d1706bc98499005a61e43bd8e111a0a0d84b1f978d0e3a2d8c54c8b0f30fe2bc21d1d7770ad61ce40168d7b0932300c1d183570c9a023c91543a39af615acbbb873903ea00b43bf92b931324c3c1d185c1011e3cb48ec464d961e33f4578464b810e61e4af487791af6185c21686e504ca02bc320d1dd0c4b41b40cc8f928c471c0c382870118bd185ea83832b016d184e2fc80492b5d17ae20192bb0c7116ee39893592bd2023a1ced447073a12822a4c5bb0a92152c3a980612c0a13d22cad0b3031e406a2b0d4a50ac20fec65245479b9a1174497453b8b02160c28598e4820f041c093451792c62c2a1dec5530d8616cc15e82bb04a10bd633a83fd1116120c387956883db29442cd8e86807b2b042a2851b077a00dc01e81ed074a2cf459c8b3f0cb2358459985e705e90e962bb851683db00f4ae38ad0807b00f401b8ace807b2b04a4a80371582151459d893110ad00de1de8ac10a86151428d8499258e5e4c40f803730f21dec708835702da00f40f68b2910822bca01ec037077a5e4c3bd877d2eee07d424c854512620d8454c863724ca1b749638e112f1a05b4c3c85430bce583427c803d03760dbc0dc8ef1150500f6509946f0a76552c1be4037877a5e4c96384991582151c2a185450a3616842d1803d074a00dc54c84730eed0e96088866b09ea5ad424b403d986a2a445948af303ce132c01e403786be1654560881f0a86151428d85eb006e07b61d28aed03d917ae38e835f297623d498b85eb30962bfa2f5d35115c50ef61de95c30a8a2b442f38abf158224c4c3945e78aea00da1decac10a8e150c28d85e72b8e04442f5861315a20ef42658617094e2afc88b98488c2f1a34361936119ba179432a84ef159d184e2f585e70a8e150cae38ac10c2613d425384cb15a20ef428c9849157d184e2f385470a860444309837506f208f406f46138bce571c1b445e78bce17ae2a28acc8bcf179c56543a595e22cb41d28615164e17a4c9045e795922b042f38abb0e06146c2db871f0bde17ac39f88d50c260d740f64613959e077cad688c9157117ae38f8ac10bce146c2f586132b9a2b3c0ef8b2a8c272bd40ef8af68bd71c7c2f78ac10e06146c39f8e1311a5179e71b8ac88bc71c1438e8854806f0efc01b40e78c8e18fc07386e08b832c9c5598a8f161e391c578444586821702087c6ff0c490386432849f01c21114478401b8036043a04dc01b0135037e00d80de8527006c14945cf80362702214c01b0851006600d80188b77006c38a45b18036192a158c01b0561045e00d81168b53006c32043c580360f122cdc01b14a9073e00d81ce8b27006c829458d803646322b4c01b213512be00d84ae8307006c0c141138036044a2acc01b130d154e00d8a408a9f006c70a429180360a422a6c01b13ed14c600d96d88a3f006c4ad450580364ac2281c01b149d13de00d8a4c81fb006c07e44f580361b12256c01b0959134e00d89968993006cb6e44c58036) (ReplayFast.packedGroup 6 0x7965ee929f137507768e4806a83a32afc0f481f503a2077498e820c83bb2cfc33b8b3b0e3a1f8458941d183d22afc10681d1263a2c4a0e8c1d1081a07a42b981e483a3080c39681d10a8a103434d81dd1e16094a106c1f515a1080e0fa8ad1157e07a41fb81d10406114c54c84b3157e0fdc33b81d10419080e1018b1c841b23e447a8e7b11561e8422782c9213a0e9c2f28c6928ed080e1fb92bf1836114c47c8b3122ce2a620fac1e9081a15c40e8840d0d36080c0fa81e9041a2cec3948b130ec607443ed8253881a1a6c90c98ef108e60b4c26420da42607d45888abf03a2486494f8a99279e4f120fac1d1157e07a40fa9213159d07d658986ff1aea2734586820d11d507a60ef811b805a2afc08d8b3d16522a442da83f70cee026c204989515c1046e55f81d1081a1a6c08d81e903bb0774216921a83d3567c04d8abb03ea3c340f4411b8ece046c55f82531616388c5954253b0425f6c58a8e491175080e25d921883eb0fdc33b865b2fb21cac1218a8483d30fdc33b865b03d219dc1ae958d2a663d4c20741e9952a2ae459582430b6a1ec48b541e58d3612ec0e8921883bb12ec7d1806683a311fc55f411ba3022c8a029c9d508c22362004c04304420ba43f6811b00a61f1c00493e882f73cf478e81a91eb105de12880b7073d053e5618acd0dfe1db456288e911321bfc29381770bca29f4333814f0d8611ec0bd414f80224e6c56485e9158d04a62fc81e71669027e1ac83fd02f20c3c36a86c90d9e1b5cbe640678b4a02da025c14f00c6012c5688171013e019c047948a80cf053c0318129258e019a094d795085a202a033c14f00c612c40e88ad1009625740b8817f00ce40442169012813f05fc010802d0ada078c16f90e68097012c04d8b3f0cbe335c55c8063168e053c0948647152a027c5358e2882532cfc3b284cb10ca578c582409f813615b4025809b167e197c0318cd7029e4384405864880cf335c08c8da5209a3162025c1290932018c66b814f00ce12c40e8809f0392071c0ee804b04fe07940f4864714a223c4af383ed022107a63b28499009609fc0e481dd096207440f4938d06de0dc419b895102fa27248b941e9896212640e881c903ba012c13f81e5129e1b0c82b969f261e3caa0f2c499129e10e4208404b839212c43b2897900965b1c90580ed004e5ec4b4f86c306de0cea0eec4b10eca168c4bc804b2d8e40b4076409f80c6053c24c812900ce62ec258871919ae1d942658b470b6a027c28d81dd085209fc5e18c211b4a244c331824109c235fcbcb886083bb12c43b2866d101625e4c4185870cfa16a40be86c3092e10fc03895112d3d0746a83832b013d019e4a78063029e15b4047880b00cd04a624c876500c6053c01082df0ada5e544a7806780ce0cacb1f812905f9019e66b90672dca369432f81e480c72df40e88067005a07a403193231bb5018e03381d1005a07d45be8cd709962d1c03181dc83d307d45be806703d20d3c93188eb0fea09841208be883d3410c0e841dd95322ce459f90e103ba0e42031c11903ce38a493183af0bca23a4184885f00c507460e8820283bb1fdc20e41d183d207440fa81e919ae053c08c84991a86351c318817f0bf207742b3901121d25f7c09541dd9a8e132c4b48d3680cf019c04d81e91941019e0f48ca11a1e197c03381f519ae4d3c0b6825303ba2e82129c16d0cbe0d3c2b141ddaf7e2214476825280cf343c0fa820316fa498c47589e700ce30e4684406799ae0d8493188e3269623ac3fa8e290bca0d3c34c8249294e48f4a52863302da099c19f809d16660b5c03381dd3015094e86e8390840707d46848d0d0bf22df47148d0e83eb07a46258c871572335ca53888511da4e7c04d8c8a83d3335c0f48ab904ae2a520f4d901064205fc657414f996a335c0a782cd16f9074624c8ae4836f15d42f395d6829f31543308c65072a0fec4cc899d0b6a4d4448e93533276220c44088850bca088c1ef884510be23b420b94e509c611ec06c814f0f521f8c0db924d2fda19c46438d6708e2322a0dbc1d104aa07a20a6c26b085a61e2096c40312f5026e0168499015e026c096814d0b124b1cbc98ca52a4e334c71a85f90cae16d433a989132b624dc6ce88f907ae05544f388ab249a14e42e186a71cba0edc43b848f04a6253478f414d8932026c01689bb015e04b432b8675029a19bc0db8b11175206fc0b8888b260a35bc6c18559180a52d412082a706be23e444787ff115611ecb828e5d01660cc46cb41b7881a195c2da86750e3a64ac38085f932b624dc47c88f51b3a149c29a8533071e279c9c888ab262e0edc2e186a72fb6397423d84932d2e16f40db83f507fe110c155957b141a285c1988a22836f22d42ae8253099e2534155414d9376195c652848b07f6102442288ab083256bc2fc9780825b026c05781f5025a080c652412d815e026c24c81f5005a26ec33786751b222c2cc9588f911ea23ec73d9391262e1e943ec81bf02e20bd4a5e941f2b2616446b584c70d96134428d8533092604b42ac81b706be3002096cd81143604b45f68edd1b1a36740a697fa840700b424c89bb0cea0fec20488ab1b222dccc718bcf054e05b49a78c0083eb126404d80af0cea00b49638ca51b221c743c188f5262e492c585409b805a07d467b81f5005a026c6db80af0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x43548e296e305a50b7621682d5a01e0b4e9058b62813b09b40159091013a0b4c7f28399051f06d414742d381860b54abd91dd01c62d8c2cc8ce8813b09b4130803923ae00ac84880c32096050c0198043014e28d4b78809d32ad04ce099887084c300e48eb80c307b60f5c1ef826123a247348ef97531b9610ac5b1428f86da4712136d1db04da226c562426d80720b4a110c7c102671f34099421f844e0dc48c2409d851e477201cc2210072442404e858900564244061904b028600cc0218399034606ac16a90d5238a0224035821f12ce00e4884802b2122068c86a826d23a247741cc83cf07aa473c19191cc843f086410f91651a7a450a01cc03904410b56061806daaf601b2164c0332cd64dcc04787c72db508860159091059244240d190d507320884abd91db0ada094c2b58ebb261e1dd4b559663305e5042164c449005a2ec2163c2530ada0014389808e84430884922910884430b1c11090d4858f491413642c59efe5c8c8ed426da3ba5ccc106c02b0731030e106802b2122030c86a826d01c606bc7f242afa3be175c8b2426da3b608343f491dc8187476c1068103322e030c8ee96e3203104062d292828187477410682af0202473c284820d02be3b5c061812a820300ac08083a7125e09b2157c59923b50a3e21691da850b10342b5423f84a60014b1f420d841a4774015823f050a18ac2d9973307310a1611f963f000a09b68ed82539b3e15b211fd0d52212088601581a321210836884802b21225abc100c1a321a904068ee8ed709f609b207bc25500f5027606e809d23a102ee06a82c91efd02962e49164813b0354067809d1efe3f9424e94f8813b3b5c06d80d5019e46147bf8fe529f2593c2118435050900ae01591dc808f3fbc86a40398b46476a015c905013a00ac01c8f7f019a036406b8fe523a24614231828f0b3e0dbc9018582805700ac7bf8039813a08048ed402b8202469c8eb81550442083486a809d02b200e48e7850b01765bccb09802b01ee412ca9e91d1008e095c20991cd058a029cb3540478062469c8eb815530820b14b3a80a72d8a3f943d4840d2e4900e611090d5010200c408091a723ae0554106804707a208fc4e393730f6e1f1c052840d04a6320c825984100725fdc8a182d92265094e08091a723ae05541e88031008e08fc9b987c704424354a9f8c83209508fe08080a684430c1c04e420d813a320c82590d5201e3fbc100c0e91325043648080050dca1b74086822f26ae111c16a80292da504060808fe5013a0db48e281b3060e4352080c09d01c6264c8ed40fba39a61043de409d813a576c04e9303221203ec2c48905246a476c76b90d5034a3f940fa837c81f7241410682d2814f469c1108100813b4424157820d09ce13f428591d7239e054c02383d11906412c01982dd234e03ec7bf809d07c246148ed80a70402015451a420185be6102080c2c72285029e82591d707a23b5c2068101308210ac21b842523a2029c7f2828511dd04060a982010a7102768eb83d1008e44240a98ed70b1248d48ed809d03ea08fc7f2840d08565bbc8e698410f6e20b4129409da212475c8ed9235234e412c0a98ed700d602741128dd702025ccc3e398412a7e435211fd1a7209600cc8eb8c8923be616c11494dd305a610207dc2dd190613f428591cf2212083407d92352c66476c7f29723047d03ee82591d707a2139c8ed80fb308210e416fcaad016e26ea07dd67d01ee03eca7d90d485bb13f488482dd246a4f2486a81a526ae3f9401196e085bb083427e82d3a3b602dc56242af81ba035406791d11efe58cc7f2420d99062ee47bc8fa882a31cdc16c808e81770f6c130953d23a102767f29109234e01ac0d2839923ba435404e916504e20424b4391d700623f942ec82252212054406d82a9195a01dc03791cf07a2083415780bb0b1248d434d848c813b0424b4391d7221201ac03f809d0062089406d8cad239e271c3db80a3252e1bca0a4c14909d247348ef83d30062010c169918505be0e6c29b882f105620e41d886030b8e17242fb844b22ca0b7402d42df8086477c8e684e902920b4c8c2851b07a600c416f883910e214f4c2d85ff0f3a03541b8910885bf0b4c8c283d300620ec430185c70b9217a42f6844b22ca537416ed673019a3f92169c3d30062035c11387a90f3a53744188839073617a41d842c981ba033c8ed91d12cc23f92163d1a704364a5c8b242c5808e1764b3a91ce85830f942ce84f912d9099e16982fe84c30f441eb91cf0706473212bcd5f2a7d095618998f505fd094e1c083cd072d083602383d107c1080e11c83e901e600ea0f4c23b098907962d19238831326ec01681890ada435a0c4c1e9158a07943778c830312443a0fac9ad18e25d5423184310bf906260d181891e7107a60f281f5190605640e580e303d107d65628fe301c621640fa8f29031e3dc20fac1911ee10796abd81e519063dcc4aa41e5958a07945dc418b8b2a062c0ca900c83d307944608ac483cb26ec0168f25137600b4562899501d215b446e84a914a606cc7a48199202100564dd80150e62079401695eb158a177c66581e91a6a62845c341e9a94a221c677939314b900560168ac502e2079456281e9199615b426593d71aee55a400a888108f6355442f992f14ee581c6378a7b2f6107a66758de11995) (ReplayFast.packedGroup 6 0x3bc11d81c7142a144439a804d057e071c02c812b009a0dbc9c680af07de005c96397b3064902be34d80ef038e07a42d2836f023a02bc3b286b50e3217442b8817d088504ce02680ef04760dbc9a182be823f46a48f3873d23dd0476905840a82170ce416b941c81f7316c73340d9956630d455c959b155d034e00b801a80fb05fc6dd8f410476006c03e8f330e7a3a8a05dcf51085a5d82059cf850332414202cc1c706e202ec02c836f28da02cc02680a787de47b202cc36f06e2016402680a6819b10b4c5740b386de03341b88059009a071c07780b3024a008c0608fe281670334059842d201d0336059842d038e5514b958b6281670dc402c81c7017602ca02ccc8300b2507205dd545131205fa059c0050b3a0134077837106de0a94a3680bb01661d643ae86e72e6a23bc7f140b3813a2a64568893129761a0c7f188f901661ffca8a8aba817701341b780a7952e4a9c7f1409d95f62aea031cbf1159d01460e88abc809b071c02882b306e20132028c2b70566071c1b782a500a24b1c01681f72a0204ac00d809d085a026c9fc80a5014e02ec0318b2a817719d405d8ae115ae2b74bdb8ad281770d7419240a782fe04ac840409d8036071c028812b258e540401682b706de0a94bb0877b013a02965c590f2813b2d8c55d8f0d00c60d74acd8799152101f690f8c3480a3014400d4053a11e43440d891c080a303bc15981c700a2285428f80171fb64d3c18386ed0df2482cc8b851500da2d6c5b1842d0929014615981c708e603bc1b8836f0036005cb078fdb269e4d9c18386e50dda482cc8b858d00a201b45b1842d00a501b6567806994fa0d3c5514053a36a45cc7c48c3480a303bc0f2859d07d646c48a99229214e419c7c78f2d05ca097c028404d9c9a0494014975104cd011e10381cf04a21d72020c137027a13540858970807311944be80e708b500ae0b98ee48037006c01380bb2211009e00d8ed7004e3f9406980cd01a247447bf918523ba167c8ed89d50d62014a013d57b00363dfc06c91d11dae4774231859f268e1e4200dc0470072009c91a8041234e006c7f2802b051e4242020c0c30072010402391d70a3a009c8e883db0056424482580f900660c240538df6808300e48eb8047004e47441ed802b2122030c82580f90286010c0208527009a047c03691a700d229d2036c0470072009c91a858900564244061904b01f2050c026811d023e0b648ee808f0082139c1b6869e80d3030c184806c809b00e48eb802b2122009c8e883db0186412c0a1803300861f1c9b9804d234e0e1c10d8229228645948ef81d909b1013601590910086030c8258033028600e48eb802723a20f6c3e39373008213a48e784e7008e48d41b8806b044e0864157404180564244061904b044200ac84880c32096050c07c803923ae011c2c4802723a20f6c8ee811d023e0b640478737026614f2013d1dd003600ac1cc80470b1201040348027239e0f8c01c91d700564244061904b01f2050c02180f1097a103402684e70a4a18ec1e091cd06fe0bec155839700f620ac0b287cb234e047c036c22905b24964adc91de809b009c8e783e30082011c2c480f1097a1034034801b1fca00ac84880c3209603e40a1804d023a06bc3e390d50f725bbc162404d808e162401391cf1b1603c4034803923ae00ac84880c3209603e40a1804304c2027467491a7044a08a48c286b923bd009e020801b008e162401c91d700564244061904b01f2050c02183d109d24774034809d041a03c401391cd009a01b420684771f0220c416c8873011e1cdc29e406d81e24d1c25e404d8072475c015909109d20f44061904b01f2050c70c956d009a10342ff989b23bd01a623d803923ae030c825984109ba476c21580688083006c7f280470b1200e48eb802b2122030c8258143089601f403691cf09d20e640d791dd01e24354052984107d2009c0a291db1efe0b1c02040a5803600ac01c91d7212201b48e784e90896030c825807d073203c48ee80470b1203e40a18043013a009c8e68603107620e43e18871023a047c0a8853c813b00cca6e8737059101f601c91d707a2473c036c45d23b9006e00d91dc804f0fa4100401b808e162401c91d71dae006c1e583db0716474200dc047007202748e7814923a248d401380912bfe05fc987801b1fb5009e071803923ae00ac84884e90186412c0a1803300864354013844b2af63dfc036807d00f20fb40e191df0182009407d879d1072082c05283b281f7087c053407d80da011c01c91d70186412c0159091040203e40a1803300860634040966b03d60dfc151402781c600e48eb802b212213a4061904b299a53f4a9a802700fa3dfc7f780fb038607ac100c215014e059403d41eb806607acb6f41c384d200ac84880c3209603e40a1803300860fb48ef8789230a0dc40538e32829300e48eb802b212216240618ed708c654d41c58f7f07d20fc4c208148813b011c01c802b2122027488492352e66080204ec04708d6162476b80e32dce3304a66967b1efe53f486a8093013a0f8c1c5409d9dae47448ed806d038618e421b96c480db00e401590910186412c0a191cd3082104c12b40478072475c061802b212209b404e91dd09d2473c16f806d0186412cb738cc1008d0b7e136809d09ce00ac8ee820d1fca424406181af036a)) (q (ReplayFast.packedGroup 6 0x3fc428092a6833b10b4075419b80060dea0c6c2e71545062e2ce922a830f00b4551808f085a0cac1698aa3005a023c216817d8656403a0bad22b0136185c2b3817f208904ce5518133085a185c04d817482672a8c702813282ef46fc84681b51fc105be2a9803f063a0c6c0b784d32d9605aa0b7c31d09a60ef20b5c0b70b650566a3e8aa282a31cc4af5414984860d240bc929903a60cbc44286cd11da266a0a2c03d0b59050e04d992c826b103401581bb0267567c09991c70f4504cebc68fc6805704cc09a80a1005505062cf808e805743ac04d802a826b4484acf99170c1e04ce20690412241031e063868b0dc104be18b800306fa01b44ff8553009a09a41b48989059e057c19e928314a103e60018140809b00b494f929b17020d5c02681bb0aa603e40978abb170200b494f929b06ae01340dd855301f204bc64f840d2a022d9c1a980a10ade3dea097c12f02662a640b7819f168504ce099834900c104ce8248b730e0e0fe453e412f959e2dec2e28cee81f301340978b81005a03e464f929f17a6154c39493590d12000c0f18c8d115e11b43368c8f0d8202e4078923910b251d46488c2302320d447cb412f81f22e0455d40f981f24a6c1ab802d025e32cc65587070cbe0fe455e412f809a154c94d836d03761ca41ab8689000600b4457866d0d8203c491c947514e61bf40978ac7159e40cc551412f82de04bc66a8c3706860672097c16f0696101c40e865f197903e694d8357253e000c0168bd517ce2f7c457865f17ae0ff44ee8a98809b04bc5c0802d01f2327c0268e61192101365c080f9009a323207ccb81000600b407c8141002d04be5c08003028200b400b40f981f201340bc812f1b7a208c4428560825f4a7c0168be681f3013494d8357253e05e40309299065a2f52030c6651bd9013600186890cda1b0425a99070c2201841be4003848a000a01ac0f913c1000e01382bd057600d40268fb50005042e06c810a801700b4005411f8b2e07d2027c597009d03ee1b5870881df253c87040ed831640fa02cc01100b1039eae385ba81c31d8c0cd40b5885a15b2057c42d0add02a632780e6813b167c6c540678b42019a036c375004e0dda034c83705b501663b1899e8007009c01a82bd057601340019122809b094405b80a90eb900d615d82bd004e00d40bb82bd00c2184401a8915063a0dac00182b7005a009c026833b29ae209c2b68d5a809b0c5c0264035863a000c15d802d09a612bc2b9912280070aec15e802d0b621cb42c9805906d6018418e85690dca000c1f1892f0036005c9e4833880071cb415e82bb0b26016418e85690dca0adc030988b000618441b585b104f200fc273802d004e245419b8035002e48d201ac73719e2229c8dd9101237a44dc8b091c302a6037401a8223008a605a02cc02706ee0af415d85930eba1ae42d8803f005a009c02c8c6321ea0c9c66587f31512104202cc2bb057a164c3ae86b509ee1abc0f18059026a194c15e82bb0b261d7427b970900b222e4c3386b503c61abc15b86e10d72117c01f833d0ca214ea02cc2bb057a164c3ae81e3056e13dc3a886110b6200fc01680270a1605ac05a850b0d6a1abc370846706d2272419a80e1030d013601680d2809319b421f40278092009c02681df00da2b3c0578068809b0124026837106de0274a258059015e023a04ec17f009201341b780ef10b2009ca75806d1e9a0dc4076406d809201341b7837101de072c0ac8859004e077c04e8643226203ea024c06d009103ee8d480fb05ce414207dc0ef2352425c8b4814704360c2c40987c31bba2164828406d804e03ec03680d881670d7c08f406d86e203bc0268859131203ec013836f023a253c059835f023e3f6c9a7806d0776189208fcbe706a23afa07dc09b06e203bc026885901da3d3401340af86e20dbcb0782cf2ea20bfa024c02715a20124085802706de29f4567834f0cce2a8ca36947d02da2a64341931e8093026c56880af1576012428c40af805a2b34563837106de0a94acd8acb2bd202bc9c680fb15450126568802d12622b345638027054a0adc5658a7d0c0219d4acd85f91dbe1aa459080488217018c55d40ed9bf2393206cc0d90696637a06ccb6706a6327a057d5e906550276116837106de4e6c0ef8303002d01f6183810a80b3513c394805914e501b622f86e50dda016628f8756809b0dbc077804d00da0164413842d00fa0c1c790407d86720b5ca0e87be80b301b42168059009a0dbc00d80af013a01f42138a97131e4a9ca7f817f0f7d02be036842d06de47aa053c12f01d901f605d83ee80db013403685531e820dbc0369489005a071c02c812b009a03bc1b8823304761d740f280d3023a01f4192406d80da48aa03ecb6321d901b61b785a3014e01b4057807d2686071c02c812b009a0dc41b783ef01f6047c61a407d815e01b42d181c700b204ac026837106de0a9406992c701765ecc1f7807d01f60362057c1c700b204ac1b88c7680db029c1b780ef023a583c02c93672896168c0e3812b009a0dc404d801b22e60c9403689b5129d029e2d181c701de0dbc11d8a15015e1be4375827d014e537c19c40a7809a02bc1b786eb0f2a029a057c23b01be03bc02680af0c120afa057c0ef0476071c50a85a3009a0dbc09980af29fe0c1c9618339014d02be00d81330b46) (q (ReplayFast.packedGroup 6 0xcf4154805109a601ec1f184a5003900de04c82cf0ca2093c12684c1014a03cc01b807b03e20e3417f8305005e0dac081946c814b0b3c323863f0132029407b80b101e20db403d8e5b1d0d02c616780990162095426940b18c8e026431f80a501ee047403880b0823b00141248779066a02a425785731bf903de1f886bc81630b3c04c80f6814b026405284d325060de2052c09900e255440e5811700d9026618a806d013209240548335062a26240ab815f1be90266167833d0eca0c544c4815f06fa1f5418a898902420262028c2cf00a249b41678051060205a418282350a0501460b180510a060b3cac2825480a3561407c403784721b1a00bc0170e6e00dc002959f24ae4f6c31b863d0cd6029405b803d02d2567c033842d106a11bc0288aca814b62c401bc737154600dc1528239014a589405882b7153207dc1418683158a1c1400b871d06121e0c3a088f911ee1fd444c8cc70e862a1458585330cc6079c12085ff21ee40bc841956504c502c605296250cd661e401b8239002e1cdc96380b7085a019c2d496cb1eca026cca1836b01622aec54c81f706b60c92052c01b006e0a9455187050e3a0c2404d8abb014a3c3433a860108d100de00b8309006e05941bc83570136047455d99570281059601b8ac500d657c45518705061219acc3c81651c0e0bdc4f18a8482cb0c2436086c30ce217943a04037802e1cdc01b866b30f202dc03386c3047a125a01bd625258e005c184837906ae00dc08e8067305a026c55d81410a36613201bc017006e05aa0a0caa30e0a006c8fb867531a1047628b8b0e802f005c013836d003605dc551811d0cd607b493f8abb068229f208ec737002e05940a0802702ee0c248858acb15462b1400d871d025604744f18b0a82ef0db403594ad2bd256b453e950115961bcc15392971a9e2a6208ec5f912d60bac83740178282009c56281bb06da01ac00d817700e2085411a831315461c1400b8105023a45b4760890315261c74927858f0b2222c42998535252505de39b814100360594013806b06da0c7c16c81cb18ce16fc06580e31f0a3fac12e807f01461eec414806306a905063c08111804e07241b6819721da05dc0cc836d004e05946e7824902820744088831e8333583ca3182cf1532209c26f8276832f006c013806b06da29f412e8f852d8e482cabd802326ae3f8a0c7d05105d645220bbd11715a105066e782492f39049e14c82771531020e0418df4821b06b41d0410182b60432074d5b9229902ce0b88196815b492c3e892328157132ca2388d310b61c0ccab89e3256e41d4270822905860b2c3e4405382ca014a03ec24b053a0a5414f405380a6482c02999170202009c07481ed00fa0db49d08053322e283c361823d015602b4016855325361054093894f0166237409dc0af1c3a1082093c6070c224a6c2a9802d141e38742c185eb015e05da056c0ab00a6645c05640ab81d201f4013836d26861b0c11e81ed2742014cc8b80ab063d04060808b62815700b4055801a81eb3eac7c58199003503a6029817f06da583c7748127028204440e1807d004e01ac17b8277168502b6047842d16c502ae41e80b3129d01f602981cf2bfd014e03e957b00fa03a4056854f03a605042cd80f51d520db42058c6703b2263c0c780ab2a02005c01197b10276166402941d9804e0db40f4829900fa03a407a840b03b2006a0f4c07d01d202b40e981411d52110418f860d2c290766213870d1541049e0a0831e815b03d403e81d30282319c01380ad01d20db4205801b2c4a049a0c7d76916bd049e6428fab031e3b82056c0e9020212b40568023024e403a0e9c07d18ce009c0e998a32a01074e03e8c670aa613aa07ac07d03d2319a03ec1d301c603d41b6801b002e01f47f141d3803603d41b681d282830504a2881d903d303d496395008283006c18d823d00e20db4013920b039e05fc04d8bbd03d2512cb4481411f3107a6c8b894f16c65a24059883c83b30c6cc5e836d0036074e00b807d21b23f8a07ac027005a2d7c18f98bd28a208bc11e92c70256006c07a81d31f7a026c5c541d3820212fc708926500561b74b5240f5b0f2040427a402b802e009c0dd80a50c2a3ef47998101005603d20e1c1c3039f0db4013817f0492074418f81cf02220a620e8c0710b71073e013836d063e00b407181cf03865e7412480d28387070c18f41cf863e00b408880d2838700b49a780d2833b082c968862c8223009c1b6960f0416083c124934f11a25bec071838500f503160628a98820b48eca168105067103ae8549121128a06ac04491ea8127058c01395450711012607580930576009c1448163022215341f583f30c8a067402497b2833b03ac013809305125abc3d140eb81260aec0018027033a03ac2d986b709625cf435884d303a2070c09081ce83a3009c14441cf8f46283c32941c3804e000c0ce80eb012616cc258973d2c7e1e8a0ced22b0127009c001819d056e0af40498c830a45024e049819f804e44f2049c02700060674049800d1906009c5dc4093833e0adc15e80c1254e00940118093052615b20cfc0270006067415b82bd016e16a40cf81c3039e0034b3480c10f4e23020e7c2bd19065e6cb6a91f88387009c05b8003033a070a0cfc027016e16a42d08003033a0adc0cf81c3ae565abc80f419f88ea) (ReplayFast.packedGroup 6 0x1f4a055c1f11ffe17c2050c3f101e201ea04fd5070c2e0cac2d6408d8ada0176025809b02fe62c401681208097026c00b92c7157600ac045871d158a02ac5604017957a017402582ef0cd6022c00b8005154600ac38e809b157661e40339361153261bc22288f911ea4c5c54198db23722c2a02ec017000a0bbc025866b1292179404d802b15763bbc15b8a9906b61d3a025c01701362aec045802b000a2a8c194809f0096022c56282ef0d362a1405985e50571012e562808b0056026c02540178056005c3c0811b0159012e0258b0b1c462bf2025cac50b6a2afc3408bf91c4623e456b98951509005e015808b005a012caf4805d2b3e52b400b842d00ce18dc31e808d00da11bc1ab8acb074e045433a8e1f018623e447b939110be1bdc050879b2f9e2c941df8b1681432c2c4eb8a8480bb1c744dd8acb0cb6017458598cb1642184a025c40d0056022c02580a10ad64e8c56540b38116655c01689bb081a2a3c5b9866b0d1661441ca89df23fa2a341dc8550815b1de456540a19582017633a99228097495c551866b00962c9c58782cd151d012e31b808b1546103401582650aea026c02e8ac100962b7453f85f9072a079c074920480972b1c1ae879a805700ac0058ad08057002c059802b009600b44dd8095885a04d2015c499005657a4016858902fe002c31880948057002c0158bbf0056002c025808b16e660845d5402b809604d40058499014200ac245863102fe438c7038f4e805712640058d43068e02b4025400b8016012c09d81de8017126401580052bd2567c033842d03be02ec619801102fe002c04381711dc100ae01580ba80eb009c26d88fd0aae02da015c075009610340ef8135085a30cc30b849902fe00b4073933d00ce1854015852d010d00ae31b802d0c2a012c09a842d081a126404581c70b46014cc2d92571b9a507401196c9005501d602581df026a10b4619802d0022022c03a80b700a6053430a917280eb30cc2d0801300ea41cc043413b850a04d2090c1710129012e04f84990096048424c8ca082433234045802d2b5a05040ef8121011e30cc9f58c988243077c2b3992c8097126402581df027604840a8856702c305fc368415183be56b4045802d011e30cc30a817f010e17e40b990f08243077c0908b688277077c01695e9029a04ea0a0c1df2bd200b4963813b811e09aa059c4990c69012e65a802d00960014a0a889c811700b404595ad01364b1c168808f02e205fc61a80b30276434402982e7219104ee059832b2025022e016808b0276026c570413b8136022c0168d19005a0fec69681712f7a220c4228b8d1b5e34ea045c01b005a04ec0458b11068e2ea209dcb29068e2dca045c02d01160d1c566408b805a2a445cc808b220501f6346807c81f347ac1398ffc813f04ec67c809f19ea050467d80f919ce2b1c0df802d19ee05c414d8ccc82832b1c09d8cf9022e336c04f8cf5005a039a08bc11719f204ee5638b9f0035045e0168cf702c2339c04f8cf501f233ec344811719f219ac666813b2e964d64619879719ee1c6c6798521153632f40088eee8277027c67a80f919f6045c67c8ccd085a15e49d18e4f2b3e32f437e8cf7185e0ff429087f1158d045e04f8cf501f233ec08b804d19ed045e37f809f19ea03e467d811727ba32aa08bc09f19ea1a2408b88ca823b13b4476409f8276339c08e8cfb013e004c9eb8cbd07fa120c4318ac6813f047467d814106ca0d8c5ef8c97013e00b4a3c8150813f047467d813b19ce33dc04f8cbd27ae336c0b0c527099a4ff4563415199f215f4c2e8c2e813f050409d8ce70906047467d8363192e0d945ef83fd013e218c0ef857c828304ec673811d19f61a6c9cd8cf3028233dc30a85ef244e149c66d93d70f1632f45ef80b9090a4f3c80141418276339c08e8cfb005a51e4bb48cf90afa30bc34a8cbd09062b1c1a881bf1b8d04ee08e8cfb02760d9400881dd17bd04ee08e8cfb131e4e6c54b8cdb19e632f40eb85ef19ee00b467c857d1366333208ec13b185e047464b8ac70686159209dcac70276263467c413b958e5e4c5b98c9702430d1c00d411d823a026c67c411d958e30bc4c888e326965de207cc0f919ee04740168cf8823b03e467b803f19b61c940108cab099a213c44288fb29762f7c476888727262b1c0de8c2f28fa325c9398b7281f31c7407c8cf910ae333207cc66b01f232f4777811780922b1a07ccccd0e3a1a04c238ac6814b15d41df85e726261444abc86728003029407c801d02d61afc00e80a50002294407c816b2bd21d944dd813b18c503de03c807105c201ec2828e5a816340140d48f9a814b0004167801d14a20cf43619087000a1d94b5783012d9619f40c9996f279251f4452892280a3251c226400180a257a400e876501f2012464180a502c605ac51e80f718c615cc11f85410cda0002052c0b100a20b3c17f81db014903de6d98a3c816301440b0836b2a8a51b2028c2cf06020c140ed8432806f0c54189807a803b014400e8037000a094c8914051803a00dc0038051059e12dc08b87d313120bfc01380df038e08dc74380a5aa8a0cf2003c0070b0100de00e82cf06c657ec03687872c0a0c5408b807b094a15fa00ec151003a12e425584b52bd2160c978401d859e00dc19e801d0626095404cd74f1311007604c82cf006e)))) (q (q (ReplayFast.packedGroup 6 0xc5c036405b83ca062c91c405780a6044202ac2490261003e3968755000a1b7cb7a875d0fe60154007984d22ea17cc080850e801f01543968755000a1fcc36f922309ce1d7439b804503f2016c2c48db3245614a402b850b245a6134835806b241e08741f48be3001e0e2c1388ffc80b7011402a872d0eaa00143f9922302a6139c39b922d309a41ac1ef821d0be600cc29f920f2de221e443880cb00b62224069405b81b63c5c7ab9197085e60b202ac72d0eaa00143f9922309ce1cdc02d8055008a054c916906b00d60f7c10e803301b6537202dc72d0eaa1b7c3ae922b020245d202ac75d0e5a1d5400287f324461cdc0fc805500af139c6d9922b0406142c835920f20be20cc90040558eba056c91184e704721cdc02d8ccb00ae03cc01f85ad038212b443c88710a16029465287ef1112335c24d80550eba0dac8f480d323c1015665283fb034e0d7c2b08055040a07fc44185b70cf6075202dc72d0eaa00143f985b31996016c28585f30ed5016e273922320f2054c2d987ad10f2222443d88710eba1cb43aa80050fe61b7c11c96f50a1e04042f0805b0196037490b920701a645ba02dd07902a645d4022816900b600cc4df8b8920d105a610e821703ee4552069c21d24460f7c3ae823909ce1cdc2e4800f0c0a09a434d82be8017002c069416580162792031c00b00c5042e005810a81df002c07741618016091a0a8c00b16ad02be00580ae829b002c50341438016338a0a0c00b17a104ee0058d22826b002c6a2413380162b3a094c00b160504860058be6823b002c6d4411b8016342a08cc00b169d043e0058da081d3002c6cc40e7801615ba06fc00b0e31035e06b8c06816b002c05a40d9a79e53f42d940c3ae665bec2d940a5801609fc066809524165d3c5b140958036008630f9104802f002c0168b71012a02945b5849d16d200845bb801716fa0c345bd40a580162dec00b8b7d004236fc5bb409580162dec0108b77012a23d43d080de812b005c5be809501862dba04ac09511ea1e8407340958016005c5be8095005a2dc45bd802116ee196498d8b6b014a2dd439194bb168502560058b7b002e2df40108b770cb200b45b880d916de4c6c5b5809516ea1c8cc9380e7801604645bd40df81ce565a06cc00b16f600845bb80d911ea1e84ac8809b16a251f408540d9802e2df4061c021311e2dda04ac1b726660efc2ba82088043002c0168b71002e2df404a868116d6129c33d8b750c4200845bd82b70d86179430386090c162de406f871d02d6146c2774095804200b45b8809531762da204ac09516de005c98c8b7c812b002c00b8b7d005a2dc45bd803f16f21bfc38e80951d122da204ac02d16e262ec010c01716fa2d0c341802d16e20d7c06c80c316d602545bc8021007e2da45b787b316d90366005802d16e22dec2a980e88187002c0168b71094e005c5be8b7b085216bc2ba8b6f136e05c453e4095802e2df47188b6c802f29f400b8171012a2d0c0618c3316ea03645b78eaf110639ecca68b6b06c65aca06cc02d074a2dc2061c00b012a2d0c0b8802d16e215e413f857716d6030c5b780b90d0a3edc22b9763074e0eacba68b74812b002c00b802d16e20d9ca77933f280e4e6c987857904fe2dbc5ba83c91ac62daa00bc00b005a2dc45b380171686500413f992c802f002c00b8b7a805b002c5bd802d0136238c9a5811a805b002c04a8b7714fa043c01687312bd6036208dc11b16d6224c53e411b821e4f5c0164095821e00b49eb8094821f002c5be8b7b021e238c08cc47116e5043e0058b7b26965de453e40e996f2201453e402d80162dec0168b770cb229f40b88dc316d9027e37f87210a4e0474acb402d80161a245b78b7b01d22da404f8b6b005a0ff42938b6d22762dd4397930a81d3002c5bd93dd01cf1c1c5b9409f96de00b40058b7b1cae043a04dd50b29662db204acb6b0906025447687a5273a29f204ac00b16f6196404a8b5114fa56743b48b670dfe29dc5bc409580162dec4c88a7c8117002c680405d9a1e002e005805c80d34b4c13d403980720a5a025c763313e219424f88af1226242415e801107ce00dc036402d809a2de2015c1792a52238cacb86cb0d9a52ac2af40178696618a005c0170f02002a00bc017258e046c025809b011600ac034802d0266061c0ba402d89961c743178e9b1102221442f88fb312200b469c4069a58e026c025817f194a05c404a90ee805b046431784e31a2d005e963804b0056022c38e809b002e19ac9b0804919ba19c40b88f3b0f0a23d498b924b294a329200bc09b0056022c00b8069005a12742588d1f1c6234aa016c08b002e01a40168ca51a2e129c7188d10805b019c09a804a802f01a423d811b0c0219d4045809f002e2dcc5c19421005a0e5424e8b7e813f19d423d8c3f188600b4a10849d072a30ea00bc47b002e1bf40348675011604a464b406980ce0584025402d8e3a132c2fc98e1117e22f40349317237230f200bc0670236005cb1f87f32746505404f812b065663bc2318df4802f00b42d38067282a026cb9e80e9002d00b6a0a982d00ce61349d1802d0236335c0a180e68237567c08d842d0136068208dd8f3002d03a60bf8f2e80fb26b49e7807d2dc1039e5558a8516162c442ee8b0e81872294c5740bba4964b6498040b396ba4492056c3072aaa) (q (ReplayFast.packedGroup 6 0xb1c491407386d6009c0398fd7190601fa039c36b00e63dd401390ff01923f7c0d280c5219503261459668818b0dac013807f00e63de47ba407386d63b1401390ff002201cc2c4807f236a24142ed91b3023e3f7c0d290cb0b06116423080c5066a0aa43ea8c4f0c710316013836b0bb646d4008858921fe46cc762811f1fbe0694865858308c201fc0c186b7189e0aa2039c36b004e01cc03fd08b21fe14bc0d18089219501ce1b5801b004e43fc06a807f038a1f743da807304be44d411980a3990617c203fcf8319063fb2039d6670146432c03f80891fbd016621e902280af0d4c00b401580e63f0a007c00f0e52004c508400f81a6003c39487930d2a65249cd806d28a600541bc80591c7d005603694fd00a6015a007d48909fa1ca4ca4939b042203fc0bf87630026023400a87930d2a01b4a3a935706361054014802303e60324007802700a60312007c06d1b66006c7e38379001e4474101875e81ff522407f84fd0e521e4c323929b2736276404d88d681ff1ca43c986950c8e65249cd8013289e53ac19b88a5261e1be407f808d00da00dc6ad40ff8eaa03fc28a4135894e15d42d74131811a3b8a075cce900d9039e07380eb02fd04be071941d012f008c0604075857a009c03a8fe90182025c7ca4127804e18647f4895280f306c48564057804e049a020c4d723d900de02081c906da004c02b80370a86016a020d2450082016a038c6c3010d010603c831700e2059ca57813106da0104097813527364f5ca2994fd04ed04d67598134825f03f4a369453025d04d60b394af01f31b0c09a40418d86010407c81359e6a021a07cc00507de1d94a3692b3059e19f40c995ff2e4e34a45eb4041800a059c9cd93d7008253f434391ef215e06d4801407980a601c40b394af06da48e40718a9900d6023407c4071826a059ca57836d00f201c407182990016583c0ce4079826a059c09c80790636156a09cc5931e0904d60b381cb062e5aaa098c3f302ce1d4c2ad411b811a403a08bc31700a5043e328983481d70cd443240e9831e006a05ec2b5017a0f0a070c363002502ae548944d150d027e26c86c280e73fec2c58ff6803b007456140638216006a030c06d02220de200ec133158264fc00e404b80c62aea00ecad109ce2aec00e804b253e1c9c54c8aa306b213c4099404b803a012c562801300e60d946c4404d854e005a025c01d0266027c566401d8266007454c84e7010e0d94009929f0216053a00ec04b010e2b1400e868911962aec1ac8abd02160182025cabb0b12139c055817f010e01340a7834501d22a8c02580e701c248ac49d846b0b9a44aa074c34505022a8a070c0e7128102ae0558abb0b12139c57f804d029e0d240a640ab8172112c2c4826909ce05fc2bf9001027253f41e3404d8e5204cc0268ac303c6002c18b94750b62152c03880ab12bd0136070804d15a1038655d80e111ea1e84238811681c31c94caf40c38aea2c0205dc01701172b3400d8353023501f6002818480e70074035402d812a57aa00ec0110027004c01693f927362a5c3b182b700e628ac05d859f00fa5b840c08d4f004a5852009c02d329200749fc842d0d2e5da49cd898f152e03840438013018603ac0a1808b02c203a42f7810e8117022c098813523c604ea098c17921ca148408d40eb8cb203ac0988d2d13663482098cc990cb217bc0fe93e3136632e2075c17921d501ce016869727362a5c03980791b9237aa05dc02d0d2e5da49cd86c1328a1b0c1188d4e805b263c54b802d1166038409c88a529fa3e52016c087131e004c0758a97017600b49818f2081c3263c07040eb952e02ec4c7842d0f2a0386016801d02fd02ee06c94fd016d026e9e4991526ad02561b1801c80eb1e3c086401d80ea007454b872f01361a5c12480952c1e02ea04dc6ed003a2a5c3989303114a38fc0138337003a2a5c452872f0c8e63e43cb8127085a54e4081811c80eb007454b87310dda539c070802d821a53fc7f1401d8e5226ec016801d06c61bb47ed80ea805b00b403a87290a4e2b3408d83531152026a075c73128ba1bb419c91e7214a06ac0da911b2bfe3fea00ec7310026021c6a0872905420d8c00e8f55247202341bd80eb1f2904be1bc95ff04ed047600d82d3004101d603a873116dd038602a88a5067d02ee1078df2812b01c415997f880eb1bb4c13812f0e62336439880bb194e0d8c3978729152e047404a89ef114a5d8c10980e100ea04c2070c72f0e6202ec653809513de5d8c109811d15860d8c54b88a529060384098c27717b5038601388fd2e561a8204ac7310176329c08e83631586337c2168a970e621b7400980d9012a03847904095812a043208ec3630ec61a24afd88cb096211b421680270b6624146ad40bb8cd204bc39787290e6202ec51e811d19da369c60491a3090223aa05dc3630e622a5c05d814317b630ac4338cb881770d8c54b8731003a2b0c65c80bb19bd04be00b812f02a61cbc398815b026236b40b48c0b0c4e36aa098c15b025e04c4a8688eb11561624398816902e217bc3f58bb517f905c60a9873119bd05a6376982682b71ca43988ce082a71ca400e85892bf6023c098c731158504be3988142803b0d8c959801d14a200041b8806c820304bccae405b80b6072494440dda1de42b40d7900081b70974040880281a7) (ReplayFast.packedGroup 6 0x2172009c0551906004c7a380e121dd004e8f681650026003402a90ef007200ec070403980722aea02ad0ef00f247b400d80dd001a0db48da800d004e01ac02a8155001a2614877822500ce00c4040819104ba036c06b826907b60f44a7e94192435019eabd8f9280ab00340b284a3244900ee0978249020100e61ae8630801b3c440b287d3007209bc08a800d02ca35045dc803c807300e464183c6807355ec0b2803b00ce3cbc01c816500ce051201dc0392af6059433988c1007900e6abd803902ca16bc1e288c1026500e601c800b075a015403e80a906c200ea054c16500ce0b8a03ed4f11fe100e60b2807d015216acabd8f2f003a0b3c05b8ff129e600e205bc07d2af63cbc00e947d007502a603e8005030a0b8a03ec3c702ca01f405b40558c8e194402a8249015211ba084c58101ef03dc7c34101860e6454a0e40ffa476645c1be40618006018207bc92920f903be0058363003602e607780f315462a6407b80b902525d9454140f79fba0b9c7ce40f382a24dbc0798351069a0462079cb4106a60502058c1950161039eaa1807081cb0e2c1c996e081c347b40d9900081bf014c03640d9814a160a06ad121215206ac8f540c5862e0194bbb80250946280a05fc003017e03145379616801f1a6c007408781ce021a04fc09f010d033e0808086819707b404340c982de021a063c19b010d00060008086800f001c04340c58a92021a060c6f5010d00fe01f80868033006404340bfa6b6021a001c003010d027634d809c814f366c04340a394a2021a050c69b1ba1025e0538086812b1a6cb8d40938d3623f2044c69b22e1021634d80be80ff154c043407b8d36114203aca71010d01ce4bb808680df1a6cb4540698d3623ca02fc555010d016634d861c8097181c04340498d16021a022c4a7010d00b6016800e80871d94047800500bd00ee09e813f00de025a007c00f008602541b1803b01c202541b187950afe010e043809506c6173c0708795011e4f5c5518133158a48c455f403b909a2842004c147001100d644894b4804b00941be400f86c6003a014c0f7014100865608ac3026664fc56840038006012415b8011004e049c03a842d007a04d406c90248007004415b82bb057a009c001837700525d54086802101f5000e0468035000626ec0138db2806b0adc0018011004e154401484fd011a356cb948f26805300440934025802201b2010c08500760dda00ac98906d10046014801104660dac05140118052012c0128073002a00d4842821b008a009c83f807f1e7a03540188bcb00423ec400887a912ce1ed4b77840d0b1215ac8544011809600441b480271bea005483f807f1e7a03540258073179600a4119802106d60cd402c87b50fba071403480431bca01ec24882bd010d010e729823301e65c7415f8043215e1ac420f83d9213101a68528069063101660138df5066a00547d8807f1e7a012c014823300420dacb77840d00b201ec02190a3214a01a6b8e83df215d016601380f3057a379424480868087248c7298233057e01ec851889f0fa9009607280c1004a5d4201ac04b045600a200ac04b005208ac03980150436009c7ae8073002a086c025822922f23a94014823301ca0afcb9a86af0dc100560138073179600a49c682d906162064ba8802506d631dc0628043009601fc11980210352005415f80c1012600d47f3817b1ff61adc018814b1bc9005601380cb01ca03cc9b88df52d5e005201ac0c50086012c03f802700e62f2c010801b006a02247f3806926e206a40bd80590062024cb418ffb002a0f7cb8e880680d30314025801b00220d5c1528017069e048402e81a9296a09040344089857a02240d18e6d018d0316025807f004e01cc5e58029018a03240728027271a4a5cba882d921f200940e688110615032610d929721f10316013802900e6031410d822b21f103160138f5900623f9c0629119008600a40108073003600d481180c9224e033c1e783d5222a444c1c1969e819f00c4b4182d92b71032601391191eb23f9c018807306d617941ee92cf012617d2062c043004201cc00d836b004e5c748938229006a408c049911b0bea0f7c967407b87960f6c1ee807b214a201c0b18e6480ff009c064972b1be9012e00d8361021500a60258073004e00a487b801b05ca00845514029804201cc00d802905ca2a8c025c02100360dac17f82cf009500ce16782fe805301cc00d836b004e00a48948045018a0adc145807f1f9606a406f908300ee055c0ae902f019e454401982e702124c0c188915722b21434656828d11e64c82062c029225201cc23e801106d2047c15e81371f9603fc013800100e6008400d8c830189033e0678fca826f1a6c0228e9501124a9c06489ad018243042258f63229e008c0d18031210654ac40a9150823f23f406f8fcb01ca022406090c10046068c09b908281bf06a484182a9019f06948604029850e311c01480cf2ade02247e580df11fa04dc07f40df850e311c067956f01123f2c0f080290006037a07fc1a92105037e74a81a92106455c09f85070a1a037c2e840cf850e0dac388800a80ff033c03f80c91f9503160c6902e80ff43dc06a8f628043009c0108dc501920e245dc402180fe006c01380c5085a0082062c07f004e1f4cb57819e80ff009c89e8027011207bc00d91051906))) (q (ReplayFast.packedGroup 6 0x5cba004c11700d9001e003800328a2045c005817f0602117c81c84c90261001e00d8007011a60ec7bc957b01624482003cfb51f8d001604180008007000c008836106da001c002803300d6003c18395ff2416645c7789001236a3e4c856864120da455c0688008801f001c006400580060d84003800f001a57fc00081c706da0044016801b000a551400a82d501721694053400580060db400883610456317400d806b000e003c00683072bfe3a74002920b066600040e484a3038e02ec8009177236a3e4c856864122e648940688271028e00c412e80ff14c601bc014843b0559003e007815f000e5514006400f80060d841b6802d002a001c00694512ec607ca003c005000e000c1b680990002645c16e808e800f0004066800100060d84003822b000a0db4008802d011e51449a382cf13120cf47b9815f2506028c00d800f08f20162007cee103223e2a003c00306da00cc0028001019a023a002c00306da0014003800f0eba3ddc02d95092a0e004a007c005001a001c016858100a200b400385810e5a00143b2800f02ce1d34083801382360002007c02d000e16043968583000a000c1b6801106c2117c3ac833d0c7e003c051805f132a151a007c5812ade1ebc23c80690112072a003c003000a55bc1b684a30eba0004006842d09b201940be4005800a001c0628001085a645c08e4007800a000c1b684a30eba0044bb1920b09b2006c7758016800b5ddc001836106da00440009451268e082c0078065322e004c00c801d0142001407a85310eb90016001801106da0ccc1b095ff2eee5144105800f00ca645c0098019003a1cb418380072e12144c05a8004800f1d9437d84f3000e02348ec401da68e5144000933300d23b2c941936b01e900660018765001e0194c8b836100020db40168019010e047200cd9172bfe160c0774013801e0194c8b80010026482c3204013805a1602007d4512eee000c1b68361005a5d3c00a81f2800f03cc000400585a60002001d60f0026003c0018001022e00740138005006e034c3ae920b2c72023412d801680070de4007801d002600b4001960f000e51f49599729049e00641588108800f000c0098005000e0004049972b2305001e00f801d001e004c002802d1fb60acc37286ed04921d94000972b0e8a001c641923b2c12048c6ad875b00ee02bc02780d9021204b419892ba803f004c002972904920004b9581fb0e89003e00e8013003e009c03693c901f602cc0079728803f0de400f801d005601b200fc021002600741bc8307005a001407880e301f20104000807b0086023c2e987330baa4acc00f8584804300740758378803b007400291ea803b10b400291ec8027004c01c801c8027004c00ed8af0001004e000946d01be0034a368001003a000c047800503121d9400980c701ce0ea200ec00128da001400e8027269e03b4049812a803b0004a36800d011e00143b2801d0026014ca2893472506096404e8095148a057cb84845f08561014089401d800200140c481bf28da037c03683a92a863e32009c00d0002381c3778c8301ca2552002c013005a006c0008057000900669e482a901260dca009c013004e51f41ab806d269e0d5c000972b020a3ea2009c357000251f406f8378801f51f40478000800f000407b8c83203d0016026805c800304cc00080210f0200142c081648003003c0028021003a1e04030835706c22a643418007003200040128aa30192004c2f18acc800f0084002801d001e1e040308b4506c22a6400181bb000e00340b695ff03722afc02280a6800f003c03f8013039200843c08005003a5ddc00187650b0e001c024809f012e1bca015c00301960db467492b33179004e00280ab004100160158021001e0014562803f006a2a64a3e80c10caa004c98d88e326964c240b6800d0aea2afa01ac00f007e0084341835f296a64944488a8502da199c5ca800d2142030a002c0210b1202340028aa3007a00ec54c868306be649401a403b80421e04007824906c2583c4988589000602fc78d803b245500f60108857158100d60109765150900162c4808d00421d941908781001e00140678aeb28fa24c454c90ed10ae00d4a35816d150a003433385830da642840398af280430084015cabb0292005a010c02d15a1003e015801d001e0082015c063009600ac007824906c200f4046922b0b0602f40239347039648e44ca8ce905222fb4034404780da026c06a403d80960d84b07802b0492003c3b2872d007a01e4038804702d6019c7ca833f0dca0bc2023c3610492071c013805503921d7422f8047067e29bcbce4071801a1f4cb7d83070081012e031807d00560144551977715320d7c025801100da04149b380e88097012c54c40518e5a0014167885309860144b7c402b826619640158081010a2a6403a835f1bfe1c7413a88f900e222acbb282a7154601ac6ec801101fa2c32042c081026619d4015893100e21e0c47a87a124c60562040c02b00fb003c568402b80562b4455d85cb026500ae55d81330f1600ac54c40798aea0214056800c80eb022c548407190ae2a12033d7330b3e10b44a293c90049015608b8110809b0d7c090404b809a01aa01dc04b00ea11740384037806e01b201cc42d0019008e0bf800c80270bb43b4400d801a0154641802700260db4a0e80232d8e) (q (ReplayFast.packedGroup 2 0xc491400799060e72002c0050006018a002c08d220e62bc003911f0009001ec5796af218d00164dd8009004a002400383170fe648ec0024009800e057c08b80030016003c0048125252e099a007c15f258a1d8c394870a8013000c005800702be4a0c17c8009004e0da4087817f001a160406c947b0582) (ReplayFast.packedGroup 0 0x400280a5000e0e74011800d261e5d8c081802f0122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37692 : (runProg 6 (evenMask 217) (s37692,get4 s37692 0) p37692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h94 h96 h106 h109 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s37692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z940,Z4498,(R (R (R Z7814 u46 46) u64 64) u128 128),Z940⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z5271 u106 106) u114 114),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨Z2683,(R (R Z6026 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R Z7212 u47 47),(R u1 Z180 1)⟩,⟨Z1156,(R (R Z4756 u78 78) u86 86),Z1156,Z1156⟩,⟨Z2035,Z5411,Z2035,Z2035⟩,⟨(R u53 Z2820 53),(R Z6362 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3978 u78 78) u86 86),(R Z7444 u94 94),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R Z4856 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2224,(R (R Z5501 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z6682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4266,(R (R Z7649 u47 47) u94 94),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5104 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5755 u106 106) u114 114),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3211,(R Z6852 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7079 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4570 u106 106),(R Z7844 u46 46),(R u4 Z984 4)⟩,⟨Z1952,Z5312,Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z6102,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3786,(R Z7280 u47 47),Z248⟩,⟨Z1180,(R Z4782 u78 78),Z1180,Z1180⟩,⟨Z2060,(R (R Z5430 u27 27) u91 91),Z2060,Z2060⟩,⟨Z2869,Z6442,Z2869,Z2869⟩⟩,⟨⟨Z469,(R (R Z4028 u78 78) u114 114),(R (R (R Z7485 u46 46) u64 64) u128 128),Z469⟩,⟨Z1447,(R Z4885 u78 78),Z1447,Z1447⟩,⟨Z2245,Z5539,Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z6734,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4313 u27 27) u91 91),(R (R Z7687 u64 64) u128 128),(R Z677 u46 46)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5147 u86 86),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2491,(R Z5786 u106 106),Z2491,Z2491⟩,⟨Z3331,(R (R Z6900 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R Z7129 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4658,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z5333,Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6170,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3829,(R (R Z7319 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1235,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z1235,Z1235⟩,⟨Z2080,(R (R Z5460 u27 27) u91 91),Z2080,Z2080⟩,⟨(R Z2909 u128 128),Z6526,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z546,(R (R (R Z4130 u27 27) u86 86) u91 91),(R Z7529 u94 94),Z546⟩,⟨Z1505,(R Z5057 u86 86),Z1505,Z1505⟩,⟨Z2268,Z5582,Z2268,Z2268⟩,⟨(R Z3074 u64 64),Z6768,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4350 u27 27) u91 91),(R (R Z7738 u47 47) u94 94),(R u15 Z765 15)⟩,⟨Z1813,(R Z5191 u86 86),Z1813,Z1813⟩,⟨Z2581,(R Z5855 u114 114),Z2581,Z2581⟩,⟨Z3412,(R Z6943 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,(R (R Z7162 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1098,Z4705,Z1098,Z1098⟩,⟨Z2011,(R Z5378 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2759 53),Z6274,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,(R Z7385 u47 47),(R u68 Z361 68)⟩,⟨Z1294,(R Z4823 u78 78),Z1294,Z1294⟩,⟨(R Z2159 u46 46),(R (R Z5478 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4193 u27 27) u91 91),(R Z7588 u94 94),(R u68 Z586 68)⟩,⟨(R u96 Z1581 96),(R Z5084 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5700,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6803 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4368 u27 27) u91 91),(R Z7778 u46 46),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R (R Z5217 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z5958,Z2663,Z2663⟩,⟨Z3488,(R (R Z6997 u46 46) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3559,Z7057,(R u1 Z13 1)⟩,⟨Z956,Z4512,Z7821,Z956⟩,⟨(R u117 Z1909 117),Z5278,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2698,Z6038,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R (R Z7237 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z4761 u78 78) u86 86),Z1161,Z1161⟩,⟨Z2042,Z5416,Z2042,Z2042⟩,⟨(R u117 Z2834 117),Z6378,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u78 78),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z424 65)⟩,⟨Z1394,(R (R Z4861 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2232,(R (R Z5505 u27 27) u91 91),Z2232,Z2232⟩,⟨(R u57 Z2952 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z654,(R Z4290 u114 114),(R (R Z7659 u64 64) u128 128),Z654⟩,⟨(R u65 Z1698 65),(R (R Z5109 u86 86) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z5770 u106 106),Z2454,Z2454⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6862 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,Z7090,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4578 u106 106),(R (R Z7849 u46 46) u47 47),(R u4 Z990 4)⟩,⟨Z1959,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2726 53),Z6122,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,Z3799,(R (R (R Z7289 u46 46) u64 64) u128 128),Z254⟩,⟨Z1189,(R Z4788 u78 78),Z1189,Z1189⟩,⟨Z2065,(R (R Z5447 u27 27) u91 91),Z2065,Z2065⟩,⟨(R Z2881 u64 64),(R Z6456 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4034 u78 78),(R (R Z7500 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1469 u61 61),(R (R Z4891 u78 78) u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2253,(R Z5544 u106 106),Z2253,Z2253⟩,⟨(R u121 Z3026 121),Z6739,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4322 u27 27) u91 91),(R (R Z7704 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1771,(R (R Z5154 u86 86) u106 106),Z1771,Z1771⟩,⟨(R Z2501 u128 128),Z5800,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3351,Z6908,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3680,(R Z7135 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4678 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z5338,Z1976,Z1976⟩,⟨(R u117 Z2747 117),Z6214,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3835,(R Z7350 u47 47),(R Z333 u79 79)⟩,⟨(R u57 Z1253 57),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),(R Z6542 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4146 u86 86),(R (R Z7538 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1509,(R (R Z5063 u86 86) u106 106),Z1509,Z1509⟩,⟨Z2276,Z5586,Z2276,Z2276⟩,⟨Z3086,(R Z6775 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4355 u27 27) u91 91),(R (R Z7745 u47 47) u94 94),(R u96 Z804 96)⟩,⟨Z1817,Z5196,Z1817,Z1817⟩,⟨Z2623,(R Z5860 u114 114),Z2623,Z2623⟩,⟨Z3418,Z6957,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3718,(R Z7168 u46 46),(R u68 Z165 68)⟩,⟨Z1129,Z4718,Z1129,Z1129⟩,⟨Z2018,Z5388,Z2018,Z2018⟩,⟨(R u53 Z2763 53),(R (R Z6289 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,(R Z7393 u46 46),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z4839 u78 78) u106 106),Z1302,Z1302⟩,⟨Z2198,(R (R Z5489 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z6642 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4206,(R (R Z7604 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5090 u27 27) u86 86) u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5708 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6823,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z885,(R Z4398 u114 114),(R Z7792 u46 46),Z885⟩,⟨(R u68 Z1857 68),(R (R Z5221 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z5974,Z2668,Z2668⟩,⟨Z3495,(R Z7006 u47 47),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7064 u46 46),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z4546,(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1931,(R Z5299 u114 114),Z1931,Z1931⟩,⟨Z2709,Z6077,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u65 Z212 65)⟩,⟨Z1169,(R (R Z4765 u78 78) u86 86),Z1169,Z1169⟩,⟨Z2047,(R (R (R Z5421 u27 27) u91 91) u106 106),Z2047,Z2047⟩,⟨(R u117 Z2844 117),(R (R Z6397 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7464 u46 46),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R Z4865 u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2237,Z5521,Z2237,Z2237⟩,⟨(R u57 Z2956 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z660,Z4298,(R (R Z7672 u64 64) u128 128),Z660⟩,⟨Z1720,(R Z5127 u86 86),Z1720,Z1720⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5776 u106 106) u114 114),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3258 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,Z7112,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4588 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,(R (R Z5322 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u53 Z2732 53),Z6140,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3805,(R Z7297 u94 94),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1208 u32 32),(R Z4794 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2070,(R (R Z5451 u27 27) u91 91),Z2070,Z2070⟩,⟨Z2895,(R (R Z6489 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z506 15),(R Z4040 u78 78),Z7513,(R u15 Z506 15)⟩,⟨(R Z1473 u61 61),(R Z4896 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2258,Z5556,Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R Z6745 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4329 u27 27) u91 91) u106 106),(R (R Z7727 u46 46) u47 47),(R u15 Z717 15)⟩,⟨Z1789,(R Z5163 u86 86),Z1789,Z1789⟩,⟨(R Z2505 u128 128),Z5812,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3357,(R (R Z6916 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,(R (R Z7144 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R Z1070 u86 86),(R Z4686 u114 114),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2000,Z5356,Z2000,Z2000⟩,⟨(R u117 Z2751 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R (R Z7359 u47 47) u94 94),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2921 57),(R Z6562 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4166 u86 86) u114 114),(R (R Z7560 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1519,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1519,Z1519⟩,⟨(R Z2289 u106 106),(R Z5669 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,(R Z6783 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4359 u27 27) u91 91),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),Z5206,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z5865,Z2639,Z2639⟩,⟨Z3451,(R (R Z6970 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,Z7173,(R u68 Z169 68)⟩,⟨Z1135,Z4729,Z1135,Z1135⟩,⟨Z2025,(R Z5403 u114 114),Z2025,Z2025⟩,⟨Z2806,(R Z6310 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R (R Z7397 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1311,(R Z4845 u78 78),Z1311,Z1311⟩,⟨(R Z2215 u47 47),(R (R Z5493 u27 27) u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),Z6654,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R Z4230 u114 114),(R (R Z7622 u64 64) u128 128),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u96 Z1649 96),(R (R (R Z5095 u27 27) u86 86) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5715 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6829 u94 94),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4416,Z7797,(R (R Z913 u86 86) u114 114)⟩,⟨(R u68 Z1863 68),Z5233,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z5994,Z2672,Z2672⟩,⟨Z3527,Z7014,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R Z7072 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4562 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z5304,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2715 u114 114),(R Z6092 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R (R Z7271 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1176,(R (R (R Z4769 u27 27) u78 78) u91 91),Z1176,Z1176⟩,⟨Z2055,(R (R Z5426 u27 27) u91 91),Z2055,Z2055⟩,⟨(R u117 Z2848 117),Z6422,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z459,(R (R Z4010 u78 78) u106 106),(R (R Z7478 u64 64) u128 128),Z459⟩,⟨Z1435,(R Z4871 u78 78),Z1435,Z1435⟩,⟨Z2241,Z5529,Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u114 114),Z6725,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z669,Z4309,(R (R Z7681 u64 64) u128 128),Z669⟩,⟨Z1735,(R Z5135 u86 86),Z1735,Z1735⟩,⟨Z2484,(R Z5781 u106 106),Z2484,Z2484⟩,⟨Z3263,Z6895,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R Z7118 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4606,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R (R Z5326 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u117 Z2738 117),(R Z6154 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3823,(R Z7304 u47 47),(R u15 Z301 15)⟩,⟨Z1218,(R Z4798 u78 78),Z1218,Z1218⟩,⟨Z2076,(R (R Z5455 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2904,Z6506,Z2904,Z2904⟩⟩,⟨⟨(R Z541 u79 79),(R Z4048 u78 78),(R Z7523 u94 94),(R Z541 u79 79)⟩,⟨(R Z1496 u94 94),(R Z4900 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2264,(R Z5573 u114 114),Z2264,Z2264⟩,⟨Z3060,Z6755,Z3060,Z3060⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4344 u27 27) u91 91),(R Z7733 u94 94),(R (R u15 Z729 15) u47 47)⟩,⟨Z1799,(R Z5184 u86 86),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5838 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z6929 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R (R Z7151 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1087,Z4694,Z1087,Z1087⟩,⟨Z2005,Z5372,Z2005,Z2005⟩,⟨(R u53 Z2755 53),(R Z6253 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,(R Z7367 u47 47),(R u4 Z347 4)⟩,⟨Z1288,(R Z4817 u78 78),Z1288,Z1288⟩,⟨Z2138,(R (R Z5474 u27 27) u91 91),Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z6606,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4184 u86 86),(R (R Z7566 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u15 Z1567 15),(R (R Z5078 u86 86) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2293,(R Z5695 u114 114),Z2293,Z2293⟩,⟨(R Z3101 u128 128),(R (R Z6792 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4363 u27 27) u91 91),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z5869,Z2658,Z2658⟩,⟨Z3465,(R (R Z6981 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3730,Z7193,(R u68 Z173 68)⟩,⟨Z1151,(R (R Z4751 u78 78) u86 86),Z1151,Z1151⟩,⟨Z2029,(R Z5407 u114 114),Z2029,Z2029⟩,⟨(R u53 Z2810 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R (R Z7422 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z4849 u78 78) u106 106),Z1328,Z1328⟩,⟨Z2220,(R (R (R Z5497 u27 27) u91 91) u114 114),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4246,(R (R Z7632 u64 64) u128 128),(R u45 (R u15 Z615 15) 45)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5099 u27 27) u86 86) u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2435,(R Z5741 u114 114),Z2435,Z2435⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6840 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z917,(R Z4474 u106 106),Z7806,Z917⟩,⟨(R u53 Z1877 53),(R Z5258 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2677,Z6010,Z2677,Z2677⟩,⟨Z3536,(R Z7028 u47 47),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R (R Z7036 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),Z4502,(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),(R Z5273 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,(R (R Z6028 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z181 1),Z3738,(R (R Z7214 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1157,(R (R Z4757 u78 78) u86 86),Z1157,Z1157⟩,⟨Z2038,Z5412,Z2038,Z2038⟩,⟨(R u53 Z2821 53),(R Z6364 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3979 u78 78) u86 86),(R Z7445 u94 94),(R u65 Z418 65)⟩,⟨Z1338,(R Z4857 u78 78),Z1338,Z1338⟩,⟨Z2225,(R (R Z5502 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u57 Z2949 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4274 u106 106),(R Z7650 u94 94),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5105 u86 86) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5758 u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6853 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7081 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4571 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1954,(R (R Z5313 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6106,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3787,(R (R Z7282 u64 64) u128 128),Z249⟩,⟨Z1181,(R (R (R Z4784 u27 27) u78 78) u91 91),Z1181,Z1181⟩,⟨Z2061,(R (R Z5443 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2871,(R (R Z6446 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R Z487 u78 78),(R Z4030 u78 78),(R Z7486 u47 47),(R Z487 u78 78)⟩,⟨Z1448,(R Z4887 u78 78),Z1448,Z1448⟩,⟨Z2246,Z5540,Z2246,Z2246⟩,⟨(R u57 Z3010 57),Z6736,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4314 u27 27) u91 91),(R Z7688 u94 94),(R u15 Z706 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5148 u86 86) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2493,(R Z5787 u106 106),Z2493,Z2493⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R Z7132 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4662,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R Z5334 u114 114),Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z6174,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3830,(R Z7340 u47 47),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R (R Z5461 u27 27) u91 91),Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4132 u27 27) u86 86) u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z548 4)⟩,⟨Z1506,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1506,Z1506⟩,⟨Z2273,Z5583,Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R Z6769 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4352 u27 27) u91 91),(R Z7739 u94 94),(R u15 Z767 15)⟩,⟨Z1814,(R Z5192 u86 86),Z1814,Z1814⟩,⟨Z2582,(R Z5856 u114 114),Z2582,Z2582⟩,⟨Z3413,(R (R Z6945 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,Z7165,(R u68 Z162 68)⟩,⟨Z1099,Z4707,Z1099,Z1099⟩,⟨Z2012,(R Z5379 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2760 53),(R Z6278 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,(R (R Z7387 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1296,(R Z4824 u78 78),Z1296,Z1296⟩,⟨(R Z2161 u46 46),(R (R Z5479 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2933 121),Z6630,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4194 u27 27) u91 91),(R (R Z7593 u46 46) u94 94),(R u68 Z587 68)⟩,⟨(R u96 Z1583 96),(R Z5086 u86 86),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5701,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,Z4374,(R (R Z7781 u64 64) u128 128),Z859⟩,⟨(R u68 Z1851 68),(R (R Z5218 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z5962,Z2665,Z2665⟩,⟨Z3489,(R Z6999 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z7058 u94 94),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R Z4514 u106 106),(R Z7824 u47 47),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),Z5280,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,Z6042,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z206 65),Z3758,(R (R Z7247 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1163,(R (R (R Z4762 u78 78) u86 86) u114 114),Z1163,Z1163⟩,⟨Z2044,Z5417,Z2044,Z2044⟩,⟨(R u117 Z2835 117),Z6382,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3987 u78 78),(R Z7457 u46 46),(R u65 Z427 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z4862 u78 78) u106 106) u114 114),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2233,(R (R Z5506 u27 27) u91 91),Z2233,Z2233⟩,⟨(R u57 Z2953 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z655,(R Z4291 u114 114),(R Z7663 u46 46),Z655⟩,⟨(R u65 Z1700 65),(R Z5111 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z5773 u106 106),Z2472,Z2472⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6873 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7091 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4579 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1961,(R (R Z5318 u27 27) u91 91),Z1961,Z1961⟩,⟨(R u53 Z2728 53),Z6126,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3800,(R Z7290 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1192,(R (R Z4789 u78 78) u106 106),Z1192,Z1192⟩,⟨Z2066,(R (R (R Z5448 u27 27) u91 91) u114 114),Z2066,Z2066⟩,⟨(R Z2883 u64 64),Z6469,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4035 u78 78),Z7506,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1470 u61 61),(R (R Z4893 u78 78) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2254,(R Z5547 u106 106),Z2254,Z2254⟩,⟨(R u121 Z3027 121),Z6742,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4324 u27 27) u91 91),(R (R Z7717 u64 64) u128 128),(R u15 Z711 15)⟩,⟨Z1782,(R (R Z5156 u86 86) u106 106),Z1782,Z1782⟩,⟨Z2502,(R Z5802 u114 114),Z2502,Z2502⟩,⟨Z3352,Z6910,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3682,(R (R (R Z7136 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4680 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z5339,Z1977,Z1977⟩,⟨(R u117 Z2748 117),(R Z6222 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,Z3837,(R (R Z7352 u64 64) u128 128),Z334⟩,⟨(R u57 Z1254 57),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R u57 Z2917 57),(R Z6546 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4150 u86 86) u106 106),(R Z7542 u46 46),(R u4 Z557 4)⟩,⟨Z1510,(R Z5069 u86 86),Z1510,Z1510⟩,⟨Z2278,(R Z5653 u106 106),Z2278,Z2278⟩,⟨Z3087,(R Z6776 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4356 u27 27) u91 91),(R Z7746 u94 94),(R (R Z806 u78 78) u79 79)⟩,⟨Z1818,(R Z5198 u106 106),Z1818,Z1818⟩,⟨Z2633,(R Z5861 u114 114),Z2633,Z2633⟩,⟨Z3420,(R (R Z6958 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1130,Z4719,Z1130,Z1130⟩,⟨Z2021,(R Z5397 u114 114),Z2021,Z2021⟩,⟨(R u117 Z2781 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1305,(R Z4840 u78 78),Z1305,Z1305⟩,⟨(R Z2210 u47 47),(R (R Z5490 u27 27) u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),Z6646,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,(R Z4214 u106 106),Z7610,Z595⟩,⟨(R u96 Z1637 96),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5711 u106 106) u114 114),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6825 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z887,(R Z4400 u114 114),(R (R (R Z7793 u46 46) u64 64) u128 128),Z887⟩,⟨(R u68 Z1859 68),(R Z5225 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z5978,Z2669,Z2669⟩,⟨Z3496,(R (R Z7008 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R Z7065 u47 47),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z4551,(R (R Z7832 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1937,(R Z5300 u114 114),Z1937,Z1937⟩,⟨Z2710,Z6078,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R Z7261 u46 46),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z4766 u78 78) u86 86),Z1172,Z1172⟩,⟨Z2050,(R (R Z5422 u27 27) u91 91),Z2050,Z2050⟩,⟨(R u117 Z2845 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R Z4002 u78 78),(R (R Z7467 u64 64) u128 128),Z436⟩,⟨(R u96 Z1431 96),(R (R Z4866 u78 78) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,(R Z5522 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2973 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z663,Z4302,(R Z7674 u46 46),Z663⟩,⟨Z1726,(R (R Z5128 u86 86) u106 106),Z1726,Z1726⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5778 u106 106) u114 114),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3259 u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7114 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4598 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z5323 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u53 Z2735 53),Z6142,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3806,Z7298,Z281⟩,⟨(R u96 Z1213 96),(R Z4795 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2071,(R (R Z5452 u27 27) u91 91),Z2071,Z2071⟩,⟨Z2897,(R (R Z6490 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z517 u27 27),(R Z4042 u78 78),Z7517,(R Z517 u27 27)⟩,⟨Z1485,(R Z4897 u78 78),Z1485,Z1485⟩,⟨Z2259,Z5558,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z6746,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1790,(R Z5176 u86 86),Z1790,Z1790⟩,⟨(R Z2506 u128 128),Z5813,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3359,Z6917,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,Z7147,(R u4 Z154 4)⟩,⟨Z1077,(R Z4688 u114 114),Z1077,Z1077⟩,⟨(R Z2001 u47 47),Z5359,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2752 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3858,(R Z7360 u94 94),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z4814 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4174 u86 86),(R (R Z7561 u46 46) u47 47),(R u4 Z564 4)⟩,⟨Z1520,(R Z5074 u86 86),Z1520,Z1520⟩,⟨(R Z2290 u106 106),(R Z5671 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,Z6784,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4360 u27 27) u91 91),(R (R Z7759 u46 46) u94 94),(R u1 Z819 1)⟩,⟨(R u4 Z1828 4),(R (R Z5208 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2644,Z5866,Z2644,Z2644⟩,⟨Z3456,Z6975,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,Z7179,(R u68 Z170 68)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z2026,(R Z5404 u114 114),Z2026,Z2026⟩,⟨(R u53 Z2807 53),(R Z6334 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7401 u94 94),(R u68 Z379 68)⟩,⟨Z1313,(R Z4846 u78 78),Z1313,Z1313⟩,⟨Z2216,(R (R (R Z5494 u27 27) u91 91) u114 114),Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z6658 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4234,(R (R Z7626 u64 64) u128 128),(R u45 Z609 45)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R (R Z5096 u27 27) u86 86) u91 91) u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5716 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6833,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4418,(R Z7799 u46 46),(R Z914 u114 114)⟩,⟨(R u68 Z1864 68),(R Z5248 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z6000,Z2673,Z2673⟩,⟨Z3530,(R (R Z7015 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7073,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z4565 u106 106) u114 114),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),Z5305,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2716 u114 114),Z6094,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨Z225,Z3780,(R Z7274 u46 46),Z225⟩,⟨Z1177,(R Z4772 u78 78),Z1177,Z1177⟩,⟨Z2056,(R (R Z5427 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2859,Z6425,Z2859,Z2859⟩⟩,⟨⟨Z461,(R (R Z4012 u78 78) u106 106),(R (R Z7482 u64 64) u128 128),Z461⟩,⟨(R u96 Z1438 96),(R Z4872 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z5531,Z2242,Z2242⟩,⟨Z2999,(R Z6727 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z674 u46 46),Z4310,(R Z7683 u46 46),(R Z674 u46 46)⟩,⟨Z1736,(R Z5137 u86 86),Z1736,Z1736⟩,⟨Z2485,(R Z5782 u106 106),Z2485,Z2485⟩,⟨Z3317,(R Z6897 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7119,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4608,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z5328,Z1969,Z1969⟩,⟨(R u117 Z2739 117),Z6162,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,Z3826,(R (R Z7306 u64 64) u128 128),Z304⟩,⟨(R u96 Z1226 96),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2077,(R (R Z5457 u27 27) u91 91),Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z6510,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4122 u86 86),(R Z7526 u94 94),(R Z543 u91 91)⟩,⟨(R Z1497 u94 94),(R Z4901 u78 78),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2265,(R Z5574 u114 114),Z2265,Z2265⟩,⟨Z3062,(R Z6761 u47 47),Z3062,Z3062⟩⟩,⟨⟨Z758,(R (R (R Z4346 u27 27) u91 91) u114 114),(R Z7735 u94 94),Z758⟩,⟨Z1802,(R Z5186 u86 86),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5839 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,(R (R Z6931 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R Z7154 u46 46),(R u4 Z158 4)⟩,⟨Z1088,Z4696,Z1088,Z1088⟩,⟨Z2007,(R Z5373 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2756 53),(R Z6254 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3862,(R (R Z7369 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1290,(R Z4819 u78 78),Z1290,Z1290⟩,⟨Z2145,(R (R (R Z5475 u27 27) u91 91) u114 114),Z2145,Z2145⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6614 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4186 u86 86),(R Z7574 u46 46),(R u68 Z580 68)⟩,⟨Z1568,(R Z5079 u86 86),Z1568,Z1568⟩,⟨(R Z2294 u106 106),(R Z5696 u114 114),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3102,(R Z6796 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4364 u27 27) u91 91),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R (R Z5213 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z5871,Z2659,Z2659⟩,⟨Z3467,Z6985,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3732,(R Z7198 u46 46),(R u68 Z174 68)⟩,⟨Z1153,(R (R Z4752 u78 78) u86 86),Z1153,Z1153⟩,⟨Z2030,Z5408,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R Z7430 u46 46),(R u1 Z392 1)⟩,⟨Z1329,(R Z4852 u78 78),Z1329,Z1329⟩,⟨Z2221,(R (R (R Z5498 u27 27) u91 91) u114 114),Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4250,(R (R Z7642 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5100 u27 27) u86 86) u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2444,Z5746,Z2444,Z2444⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6844 u46 46) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z924,Z4478,Z7810,Z924⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5266,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2679,(R Z6014 u46 46),Z2679,Z2679⟩,⟨Z3538,(R (R Z7030 u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z7049 u46 46),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),Z4506,(R (R Z7817 u64 64) u128 128),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R Z5274 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2691,Z6030,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z182 1),Z3739,(R (R Z7226 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1158,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1158,Z1158⟩,⟨Z2039,Z5413,Z2039,Z2039⟩,⟨(R u53 Z2822 53),Z6370,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R (R Z7449 u46 46) u94 94),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R Z4858 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,(R (R Z5503 u27 27) u91 91),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4278,(R (R (R Z7651 u64 64) u94 94) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5106 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u79 79),(R Z5759 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7085 u94 94),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4572 u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1955,(R (R Z5315 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6110,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z250,Z3789,(R (R Z7286 u64 64) u128 128),Z250⟩,⟨Z1182,(R Z4785 u78 78),Z1182,Z1182⟩,⟨Z2062,(R (R (R Z5444 u27 27) u91 91) u106 106),Z2062,Z2062⟩,⟨Z2878,(R (R Z6448 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4032 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1449,(R (R Z4889 u78 78) u114 114),Z1449,Z1449⟩,⟨Z2247,Z5541,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z6737,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4315 u27 27) u91 91),(R (R Z7693 u46 46) u94 94),(R u15 Z707 15)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5150 u86 86) u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2495,(R Z5788 u106 106),Z2495,Z2495⟩,⟨Z3337,Z6902,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R (R Z7133 u46 46) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4674 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z5336,Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z6206,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,Z3831,(R (R Z7342 u64 64) u128 128),Z330⟩,⟨(R u57 Z1244 57),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2082,(R (R Z5462 u27 27) u91 91),Z2082,Z2082⟩,⟨(R Z2911 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4134 u86 86),(R Z7535 u46 46),(R u4 Z551 4)⟩,⟨Z1507,(R Z5061 u86 86),Z1507,Z1507⟩,⟨Z2274,Z5584,Z2274,Z2274⟩,⟨Z3076,Z6770,Z3076,Z3076⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4353 u27 27) u91 91),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z784 u32 32)⟩,⟨Z1815,(R (R Z5193 u27 27) u91 91),Z1815,Z1815⟩,⟨Z2585,(R Z5858 u114 114),Z2585,Z2585⟩,⟨Z3415,(R Z6949 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3715,(R (R Z7166 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1100,Z4708,Z1100,Z1100⟩,⟨Z2013,(R Z5381 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2761 53),(R Z6284 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R (R Z7391 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1299,(R Z4825 u78 78),Z1299,Z1299⟩,⟨(R Z2162 u46 46),(R (R Z5480 u27 27) u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2934 121),Z6634,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4195 u27 27) u91 91),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1588 96),(R Z5087 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5704,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6812,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,Z4375,(R (R Z7786 u64 64) u128 128),Z864⟩,⟨(R u68 Z1853 68),(R (R Z5219 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z5966,Z2666,Z2666⟩,⟨Z3491,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z7059,(R u1 Z16 1)⟩,⟨Z966,(R Z4515 u106 106),(R (R Z7826 u64 64) u128 128),Z966⟩,⟨Z1924,Z5283,Z1924,Z1924⟩,⟨Z2700,(R Z6062 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z207 65),Z3759,(R (R Z7253 u46 46) u94 94),(R u65 Z207 65)⟩,⟨Z1164,(R (R Z4763 u78 78) u86 86),Z1164,Z1164⟩,⟨Z2045,(R (R Z5419 u27 27) u91 91),Z2045,Z2045⟩,⟨(R u117 Z2836 117),(R Z6386 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3988 u78 78),(R Z7458 u47 47),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R (R Z4863 u78 78) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2234,(R (R Z5507 u27 27) u91 91),Z2234,Z2234⟩,⟨(R u57 Z2954 57),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,(R Z4292 u114 114),Z7665,Z657⟩,⟨Z1706,(R Z5112 u86 86),Z1706,Z1706⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5774 u106 106) u114 114),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3256,(R (R Z6877 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7092 u47 47),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4582 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1962,(R (R Z5320 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u53 Z2729 53),(R Z6129 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3801,(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R Z1203 u32 32),(R Z4792 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2067,(R (R Z5449 u27 27) u91 91),Z2067,Z2067⟩,⟨Z2891,(R Z6478 u46 46),Z2891,Z2891⟩⟩,⟨⟨Z493,(R Z4038 u78 78),(R Z7508 u46 46),Z493⟩,⟨(R Z1471 u61 61),(R Z4894 u78 78),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2255,(R Z5548 u106 106),Z2255,Z2255⟩,⟨(R u121 Z3028 121),Z6743,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4326 u27 27) u91 91),(R (R Z7722 u64 64) u128 128),(R u15 Z713 15)⟩,⟨Z1787,(R (R Z5159 u86 86) u114 114),Z1787,Z1787⟩,⟨(R Z2503 u128 128),Z5807,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3353,(R Z6913 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,(R Z7141 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4682 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R Z5353 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2749 117),(R Z6224 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,(R Z7353 u94 94),(R u4 Z335 4)⟩,⟨(R Z1256 u27 27),(R (R (R Z4810 u27 27) u78 78) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R (R Z5467 u27 27) u91 91) u106 106) u114 114),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2918 57),(R Z6550 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4151 u86 86) u106 106),(R (R Z7545 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1517,(R Z5070 u86 86),Z1517,Z1517⟩,⟨Z2285,(R Z5663 u106 106),Z2285,Z2285⟩,⟨Z3092,Z6777,Z3092,Z3092⟩⟩,⟨⟨Z811,(R (R Z4357 u27 27) u91 91),(R (R (R Z7747 u64 64) u94 94) u128 128),Z811⟩,⟨(R u4 Z1822 4),(R Z5202 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z5862 u114 114),Z2634,Z2634⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3721,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1132,Z4726,Z1132,Z1132⟩,⟨Z2023,Z5399,Z2023,Z2023⟩,⟨(R u117 Z2782 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,(R Z7395 u47 47),(R u68 Z373 68)⟩,⟨Z1308,(R Z4842 u78 78),Z1308,Z1308⟩,⟨(R Z2212 u47 47),(R (R Z5491 u27 27) u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4218,(R (R Z7617 u64 64) u128 128),Z599⟩,⟨(R u96 Z1638 96),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5713 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6827,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z889,Z4402,(R (R (R Z7795 u47 47) u64 64) u128 128),Z889⟩,⟨(R u68 Z1860 68),(R Z5229 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z5986,Z2670,Z2670⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,Z7066,(R u65 Z21 65)⟩,⟨Z970,(R Z4554 u106 106),(R Z7834 u47 47),Z970⟩,⟨Z1943,(R Z5302 u114 114),Z1943,Z1943⟩,⟨(R Z2713 u114 114),Z6082,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3775,(R Z7262 u47 47),(R u65 Z214 65)⟩,⟨Z1174,(R (R Z4767 u78 78) u86 86),Z1174,Z1174⟩,⟨Z2052,(R (R Z5424 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u117 Z2846 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z440,(R Z4004 u78 78),(R (R Z7473 u64 64) u128 128),Z440⟩,⟨(R u96 Z1432 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,(R Z5526 u114 114),Z2239,Z2239⟩,⟨(R u121 Z2976 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z664,Z4306,(R (R Z7677 u64 64) u128 128),Z664⟩,⟨Z1729,(R Z5129 u86 86),Z1729,Z1729⟩,⟨Z2481,(R Z5779 u106 106),Z2481,Z2481⟩,⟨(R Z3260 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,Z7116,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4599 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R (R Z5324 u27 27) u91 91),Z1966,Z1966⟩,⟨(R (R u53 Z2736 53) u61 61),Z6146,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u15 Z289 15),Z3808,Z7302,(R u15 Z289 15)⟩,⟨(R u96 Z1216 96),(R Z4796 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2072,(R (R Z5453 u27 27) u91 91),Z2072,Z2072⟩,⟨Z2898,(R (R Z6492 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z523,(R Z4044 u78 78),(R (R Z7521 u64 64) u128 128),Z523⟩,⟨Z1487,(R Z4898 u78 78),Z1487,Z1487⟩,⟨Z2261,Z5570,Z2261,Z2261⟩,⟨(R Z3050 u91 91),(R (R Z6747 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4331 u27 27) u91 91) u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u15 Z722 15)⟩,⟨Z1796,(R (R Z5181 u86 86) u114 114),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5814,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R Z7149 u47 47),(R u4 Z155 4)⟩,⟨Z1082,(R Z4690 u114 114),Z1082,Z1082⟩,⟨(R Z2002 u47 47),Z5362,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2753,Z6234,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z4815 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4178 u86 86),(R Z7562 u46 46),(R u4 Z566 4)⟩,⟨(R Z1521 u32 32),(R Z5076 u86 86),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2291 u106 106),Z5691,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3099 u128 128),Z6788,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4361 u27 27) u91 91),(R (R Z7760 u47 47) u94 94),(R u1 Z823 1)⟩,⟨(R u4 Z1831 4),(R (R Z5210 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2647,Z5867,Z2647,Z2647⟩,⟨Z3458,Z6976,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R Z7184 u46 46),(R u68 Z171 68)⟩,⟨Z1141,Z4731,Z1141,Z1141⟩,⟨Z2027,(R Z5405 u114 114),Z2027,Z2027⟩,⟨(R u53 Z2808 53),(R Z6340 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z384,Z3882,(R Z7407 u46 46),Z384⟩,⟨Z1314,(R Z4847 u78 78),Z1314,Z1314⟩,⟨Z2217,(R (R (R Z5495 u27 27) u91 91) u114 114),Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z6662 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u45 (R u15 Z612 15) 45),Z4238,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u45 (R u15 Z612 15) 45)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5097 u27 27) u86 86) u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2432,(R Z5719 u114 114),Z2432,Z2432⟩,⟨Z3201,(R (R Z6838 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z4420,(R Z7800 u47 47),(R (R Z915 u86 86) u114 114)⟩,⟨Z1871,(R Z5252 u114 114),Z1871,Z1871⟩,⟨Z2674,Z6002,Z2674,Z2674⟩,⟨Z3531,(R (R Z7021 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7077,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z4566 u106 106) u114 114),(R (R Z7842 u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),Z5306,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2717,(R (R Z6098 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z228,Z3782,(R (R Z7277 u64 64) u128 128),Z228⟩,⟨Z1178,(R Z4773 u78 78),Z1178,Z1178⟩,⟨Z2058,(R (R Z5428 u27 27) u91 91),Z2058,Z2058⟩,⟨Z2865,Z6426,Z2865,Z2865⟩⟩,⟨⟨Z462,(R Z4014 u78 78),(R (R Z7483 u46 46) u47 47),Z462⟩,⟨(R u96 Z1439 96),(R Z4874 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2243,(R Z5532 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3000 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4311,(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z675 u46 46)⟩,⟨(R Z1760 u106 106),(R (R Z5138 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2487,(R Z5783 u106 106),Z2487,Z2487⟩,⟨Z3323,(R Z6898 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4609,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z5329,Z1970,Z1970⟩,⟨(R u117 Z2740 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z317,Z3827,(R Z7310 u94 94),Z317⟩,⟨(R u96 Z1228 96),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2078,(R (R (R Z5458 u27 27) u91 91) u114 114),Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z6514,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4124 u86 86),(R (R Z7527 u46 46) u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),(R Z4902 u78 78),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2266,(R Z5575 u114 114),Z2266,Z2266⟩,⟨Z3072,(R (R Z6763 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4348 u27 27) u91 91) u114 114),(R Z7736 u94 94),(R u15 Z759 15)⟩,⟨Z1803,(R Z5188 u86 86),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5848,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,Z6937,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3708,(R Z7155 u47 47),(R u68 Z159 68)⟩,⟨Z1090,Z4698,Z1090,Z1090⟩,⟨Z2008,(R Z5375 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2757 53),Z6266,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3863,(R (R Z7382 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1291,(R (R Z4820 u78 78) u114 114),Z1291,Z1291⟩,⟨Z2151,(R (R Z5476 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u121 Z2930 121),Z6622,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4188 u86 86),(R (R Z7577 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u15 Z1569 15),(R Z5081 u86 86),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z5697 u114 114),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3103 u128 128),Z6798,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4366 u27 27) u91 91),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z5215 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z5872,Z2660,Z2660⟩,⟨Z3470,(R Z6989 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z175,Z3733,(R Z7199 u47 47),Z175⟩,⟨Z1154,(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),Z1154,Z1154⟩,⟨Z2032,Z5409,Z2032,Z2032⟩,⟨(R u53 Z2818 53),Z6350,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,(R (R Z7433 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R Z1335 u94 94),(R (R Z4853 u78 78) u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2222,(R (R Z5499 u27 27) u91 91),Z2222,Z2222⟩,⟨Z2946,(R Z6674 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4254 u27 27) u91 91),(R Z7643 u94 94),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R (R Z5101 u27 27) u86 86) u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2448 u109 109),Z5749,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z6845 u47 47) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z930,(R Z4490 u114 114),(R (R Z7811 u64 64) u128 128),Z930⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5268 u106 106),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2680,(R Z6018 u47 47),Z2680,Z2680⟩,⟨Z3539,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R (R Z7052 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z950,Z4510,(R Z7819 u46 46),Z950⟩,⟨(R u117 Z1907 117),(R Z5275 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2697,Z6034,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z188 1),Z3741,(R Z7235 u47 47),(R u1 Z188 1)⟩,⟨Z1160,(R (R Z4759 u78 78) u86 86),Z1160,Z1160⟩,⟨Z2040,Z5414,Z2040,Z2040⟩,⟨(R u117 Z2833 117),Z6372,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u78 78),(R (R Z7450 u47 47) u94 94),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R (R Z4859 u78 78) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,(R (R Z5504 u27 27) u91 91),Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R Z6694 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z653,Z4286,(R Z7656 u46 46),Z653⟩,⟨(R u65 Z1694 65),(R Z5108 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5760 u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6861,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,Z7086,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4574 u106 106),(R (R Z7848 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1957,(R (R Z5316 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z6114,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3791,(R (R Z7287 u46 46) u47 47),Z251⟩,⟨Z1186,(R Z4787 u78 78),Z1186,Z1186⟩,⟨Z2064,(R (R Z5445 u27 27) u91 91),Z2064,Z2064⟩,⟨(R Z2880 u64 64),(R Z6454 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4033 u78 78),(R (R Z7488 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1450,(R (R Z4890 u78 78) u114 114),Z1450,Z1450⟩,⟨Z2248,(R Z5542 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R Z6738 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4316 u27 27) u91 91),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u15 Z708 15)⟩,⟨Z1765,(R (R Z5153 u86 86) u106 106),Z1765,Z1765⟩,⟨Z2498,Z5797,Z2498,Z2498⟩,⟨Z3341,Z6904,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R (R Z7134 u47 47) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4676 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z5337,Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6210,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3833,(R Z7343 u94 94),(R Z332 u79 79)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z4807 u27 27) u78 78) u91 91) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R (R Z5463 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z6538 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4142 u86 86),(R Z7536 u47 47),(R u4 Z554 4)⟩,⟨Z1508,(R Z5062 u86 86),Z1508,Z1508⟩,⟨Z2275,Z5585,Z2275,Z2275⟩,⟨(R Z3078 u64 64),Z6774,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4354 u27 27) u91 91),(R (R Z7744 u46 46) u94 94),(R u96 Z803 96)⟩,⟨Z1816,Z5194,Z1816,Z1816⟩,⟨Z2613,(R Z5859 u114 114),Z2613,Z2613⟩,⟨Z3417,Z6953,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3716,(R (R Z7167 u46 46) u47 47),(R u68 Z164 68)⟩,⟨Z1101,Z4714,Z1101,Z1101⟩,⟨Z2014,(R Z5384 u114 114),Z2014,Z2014⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,(R (R Z7392 u46 46) u47 47),(R u68 Z367 68)⟩,⟨Z1300,(R Z4838 u78 78),Z1300,Z1300⟩,⟨Z2189,(R (R (R Z5488 u27 27) u91 91) u114 114),Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z6638 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4196 u27 27) u91 91),(R Z7601 u46 46),(R u68 Z590 68)⟩,⟨Z1594,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1594,Z1594⟩,⟨Z2388,Z5707,Z2388,Z2388⟩,⟨Z3158,Z6821,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4382 u106 106),(R (R Z7790 u64 64) u128 128),Z882⟩,⟨(R u68 Z1854 68),(R (R Z5220 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z5970,Z2667,Z2667⟩,⟨Z3493,(R Z7005 u46 46),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,Z7063,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R Z4530 u114 114),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1928,(R Z5298 u114 114),Z1928,Z1928⟩,⟨Z2701,Z6074,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z208 65),Z3761,(R (R Z7254 u47 47) u94 94),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z4764 u78 78) u86 86),Z1165,Z1165⟩,⟨Z2046,(R (R Z5420 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u117 Z2843 117),Z6394,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7460 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4864 u78 78) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2236,(R (R Z5508 u27 27) u91 91),Z2236,Z2236⟩,⟨(R u57 Z2955 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z658,Z4294,(R (R Z7666 u64 64) u128 128),Z658⟩,⟨Z1712,(R Z5114 u86 86),Z1712,Z1712⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5775 u106 106) u114 114),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3257,(R (R Z6878 u46 46) u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z7094 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4586 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1963,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1963,Z1963⟩,⟨(R u53 Z2731 53),(R Z6130 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3803,(R (R Z7292 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R (R Z4793 u78 78) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2068,(R (R Z5450 u27 27) u91 91),Z2068,Z2068⟩,⟨Z2892,(R Z6484 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z500 15),(R Z4039 u78 78),(R (R Z7511 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R Z1472 u61 61),(R Z4895 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2256,(R Z5550 u106 106),Z2256,Z2256⟩,⟨(R u121 Z3036 121),(R Z6744 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4328 u27 27) u91 91),(R (R Z7726 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1788,(R Z5162 u86 86),Z1788,Z1788⟩,⟨(R Z2504 u128 128),Z5808,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3355,(R Z6914 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R Z7142 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4683 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z5354,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2750 117),Z6226,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R (R Z7358 u46 46) u94 94),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2920 57),(R (R Z6554 u46 46) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4154 u86 86),(R (R Z7556 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1518,(R Z5071 u86 86),Z1518,Z1518⟩,⟨Z2287,(R (R Z5666 u106 106) u114 114),Z2287,Z2287⟩,⟨Z3093,(R (R Z6778 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4358 u27 27) u91 91),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z5204,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z5864,Z2635,Z2635⟩,⟨Z3428,(R Z6967 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R (R Z7172 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨Z2024,Z5401,Z2024,Z2024⟩,⟨(R u117 Z2787 117),Z6294,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z4843 u78 78) u114 114),Z1310,Z1310⟩,⟨(R Z2214 u47 47),(R (R Z5492 u27 27) u91 91),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4220,(R Z7619 u46 46),(R u15 Z602 15)⟩,⟨(R u96 Z1640 96),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5714 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6828 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z890,Z4414,(R (R Z7796 u64 64) u128 128),Z890⟩,⟨(R u68 Z1862 68),Z5231,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R Z5990 u94 94),Z2671,Z2671⟩,⟨Z3505,(R Z7013 u47 47),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7067 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4555 u106 106),(R Z7838 u46 46),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),Z5303,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2714 u114 114),(R Z6086 u46 46),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R (R Z7264 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1175,(R Z4768 u78 78),Z1175,Z1175⟩,⟨Z2053,(R (R (R Z5425 u27 27) u91 91) u114 114),Z2053,Z2053⟩,⟨(R u117 Z2847 117),(R Z6410 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z453,(R Z4008 u78 78),(R Z7475 u46 46),Z453⟩,⟨(R u96 Z1433 96),(R (R Z4870 u78 78) u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2240,Z5528,Z2240,Z2240⟩,⟨(R u121 Z2979 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z666,Z4308,(R Z7678 u46 46),Z666⟩,⟨Z1734,(R Z5134 u86 86),Z1734,Z1734⟩,⟨Z2482,(R Z5780 u106 106),Z2482,Z2482⟩,⟨(R Z3261 u128 128),(R Z6891 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R (R Z5325 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u117 Z2737 117),Z6150,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3809,(R Z7303 u46 46),(R u15 Z290 15)⟩,⟨(R u96 Z1217 96),(R Z4797 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2073,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2073,Z2073⟩,⟨Z2901,(R Z6494 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4046 u78 78),(R Z7522 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),(R Z4899 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2263,Z5571,Z2263,Z2263⟩,⟨Z3052,Z6748,Z3052,Z3052⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4334 u27 27) u91 91),(R (R Z7732 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨Z1797,(R (R Z5182 u86 86) u114 114),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5816,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R Z6928 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,Z7150,(R u4 Z156 4)⟩,⟨Z1084,(R Z4692 u114 114),Z1084,Z1084⟩,⟨(R Z2003 u47 47),Z5371,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),Z6250,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R Z7366 u46 46),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z4816 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5472 u27 27) u91 91) u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2927 57),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4182 u86 86),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1553,(R Z5077 u86 86),Z1553,Z1553⟩,⟨(R Z2292 u106 106),(R Z5693 u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3100 u128 128),(R Z6789 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4362 u27 27) u91 91),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u1 Z825 1)⟩,⟨(R u4 Z1833 4),(R (R Z5211 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z5868,Z2649,Z2649⟩,⟨Z3462,(R Z6978 u46 46),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,(R (R Z7187 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1146,Z4732,Z1146,Z1146⟩,⟨Z2028,(R Z5406 u114 114),Z2028,Z2028⟩,⟨(R u53 Z2809 53),Z6342,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,Z3883,(R (R Z7410 u64 64) u128 128),Z387⟩,⟨Z1316,(R Z4848 u78 78),Z1316,Z1316⟩,⟨Z2219,(R (R (R Z5496 u27 27) u91 91) u114 114),Z2219,Z2219⟩,⟨(R u121 Z2943 121),Z6666,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u45 (R u15 Z614 15) 45),Z4242,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u45 (R u15 Z614 15) 45)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5098 u27 27) u86 86) u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2433,Z5736,Z2433,Z2433⟩,⟨(R Z3205 u128 128),(R Z6839 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z4470,(R Z7805 u47 47),(R (R Z916 u86 86) u114 114)⟩,⟨(R u53 Z1874 53),Z5256,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2675,Z6006,Z2675,Z2675⟩,⟨Z3534,(R (R Z7026 u64 64) u128 128),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7078 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4567 u106 106) u114 114),(R (R Z7843 u46 46) u47 47),(R u4 Z982 4)⟩,⟨Z1951,Z5309,Z1951,Z1951⟩,⟨(R Z2718 u114 114),(R (R Z6100 u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z242,Z3784,(R Z7279 u46 46),Z242⟩,⟨Z1179,(R (R Z4774 u78 78) u106 106),Z1179,Z1179⟩,⟨Z2059,(R (R Z5429 u27 27) u91 91),Z2059,Z2059⟩,⟨Z2866,(R Z6440 u47 47),Z2866,Z2866⟩⟩,⟨⟨Z464,(R Z4016 u78 78),(R Z7484 u46 46),Z464⟩,⟨(R Z1444 u91 91),(R Z4875 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2244,Z5538,Z2244,Z2244⟩,⟨(R u57 Z3001 57),Z6732,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4312,(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z676 u46 46)⟩,⟨(R Z1761 u114 114),(R Z5146 u86 86),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2489,(R Z5785 u106 106),Z2489,Z2489⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R Z7128 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4619,Z1023,Z1023⟩,⟨Z1971,(R Z5330 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2741 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z323,Z3828,(R Z7317 u47 47),Z323⟩,⟨(R Z1231 u86 86),(R (R (R Z4802 u27 27) u78 78) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2079,(R (R Z5459 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2908,(R Z6524 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4126 u86 86),(R (R Z7528 u47 47) u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨Z1499,(R Z4903 u78 78),Z1499,Z1499⟩,⟨Z2267,(R Z5576 u114 114),Z2267,Z2267⟩,⟨(R Z3073 u64 64),Z6764,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4349 u27 27) u91 91),(R (R Z7737 u46 46) u94 94),(R u15 Z762 15)⟩,⟨Z1808,(R Z5189 u86 86),Z1808,Z1808⟩,⟨Z2576,Z5849,Z2576,Z2576⟩,⟨Z3382,(R Z6942 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,(R Z7160 u47 47),(R u68 Z160 68)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨Z2010,(R (R Z5376 u106 106) u114 114),Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z6270,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z7384 u46 46),(R u4 Z353 4)⟩,⟨Z1293,(R Z4822 u78 78),Z1293,Z1293⟩,⟨(R Z2157 u46 46),(R (R Z5477 u27 27) u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4190,(R (R Z7587 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u15 Z1573 15),(R (R Z5082 u86 86) u114 114),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5699,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3104 u128 128),Z6800,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4367 u27 27) u91 91),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z5954,Z2661,Z2661⟩,⟨Z3471,(R (R Z6991 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3735,(R (R Z7201 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1155,(R (R Z4754 u78 78) u86 86),Z1155,Z1155⟩,⟨Z2033,Z5410,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z6358,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z3914 u27 27) u91 91),(R (R Z7443 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R Z1336 u94 94),(R Z4855 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2223,(R (R Z5500 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R Z6678 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4258,(R (R Z7648 u46 46) u94 94),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1659,(R Z5103 u86 86),Z1659,Z1659⟩,⟨(R (R Z2449 u79 79) u109 109),Z5752,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z938 u27 27),Z4494,(R (R Z7812 u46 46) u47 47),(R Z938 u27 27)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5270 u106 106),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2681,Z6022,Z2681,Z2681⟩,⟨Z3540,(R Z7034 u47 47),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37692 ok37692)
